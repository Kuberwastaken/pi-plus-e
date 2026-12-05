#!/bin/bash
p=$1
./rec3 2 2 2 2 $p 2 > h_222_$p.txt 2>> log3_$p.txt
./rec3 1 2 3 2 $p 2 > h_123_$p.txt 2>> log3_$p.txt
./rec3 2 1 0 4 $p 2 > h_210_$p.txt 2>> log3_$p.txt
./rec3 1 1 1 6 $p 2 > h_111_$p.txt 2>> log3_$p.txt
./rec3 3 2 1 2 $p 2 > h_321_$p.txt 2>> log3_$p.txt
./rec3 1 1 1 2 $p 2 1 3 > h_111d_$p.txt 2>> log3_$p.txt
./rec3 2 2 1 2 $p 2 1 2 > h_221d_$p.txt 2>> log3_$p.txt
echo done >> log3_$p.txt
