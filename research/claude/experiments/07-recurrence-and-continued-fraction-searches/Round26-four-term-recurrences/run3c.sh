#!/bin/bash
p=$1
./rec3 2 2 2 2 $p 2 1 2 > W_222d_$p.txt 2>> log3c_$p.txt
./rec3 2 1 1 3 $p 2 1 3 > W_211d_$p.txt 2>> log3c_$p.txt
./rec3 1 2 2 3 $p 2 1 2 > W_122d_$p.txt 2>> log3c_$p.txt
./rec3 1 1 1 5 $p 2 1 5 > W_111d_$p.txt 2>> log3c_$p.txt
echo done >> log3c_$p.txt
