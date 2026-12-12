#!/bin/bash
# part index given as $1 (0 or 1)
p=$1
./pcf2 1 40 1 40 $p 2 > hits_d1_$p.txt 2>> log_$p.txt
./pcf2 2 9 3 7 $p 2 > hits_d2a_$p.txt 2>> log_$p.txt
./pcf2 2 14 2 12 $p 2 > hits_d2b_$p.txt 2>> log_$p.txt
./pcf2 3 3 5 3 $p 2 > hits_d3a_$p.txt 2>> log_$p.txt
./pcf2 3 5 4 3 $p 2 > hits_d3b_$p.txt 2>> log_$p.txt
./pcf2 3 6 3 5 $p 2 > hits_d3c_$p.txt 2>> log_$p.txt
echo done >> log_$p.txt
