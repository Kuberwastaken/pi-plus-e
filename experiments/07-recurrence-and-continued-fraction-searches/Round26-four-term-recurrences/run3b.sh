#!/bin/bash
p=$1
./rec3 2 2 2 3 $p 2 > H_222_$p.txt 2>> log3b_$p.txt
./rec3 1 2 3 3 $p 2 > H_123_$p.txt 2>> log3b_$p.txt
./rec3 1 1 1 4 $p 2 1 4 > H_111d_$p.txt 2>> log3b_$p.txt
./rec3 2 3 3 2 $p 2 > H_233_$p.txt 2>> log3b_$p.txt
./rec3 2 2 1 3 $p 2 1 2 > H_221d_$p.txt 2>> log3b_$p.txt
echo done >> log3b_$p.txt
