import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step10870 : Forces 14 118 9 [1,0,6,0,4,0,7,0,0,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c990628f1883162882),(2,p 0x1b6d554941c88e628d1083122082),(2,p 0x6d54d321071e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step38102 : Forces 14 118 11 [1,8,6,0,4,0,7,0,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e4c831478c41852082902),(2,p 0xdb6aaa4a0e44731468841842082102),(2,p 0xdaa9a6420e3c63142108)] ?_
  decide +kernel

theorem step38103 : Forces 14 118 11 [1,8,6,10,4,0,7,0,0,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step38104 : Forces 14 118 11 [1,8,6,0,4,10,7,0,0,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step72054 : Forces 14 118 12 [1,8,6,0,4,0,7,10,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step72055 : Forces 14 118 12 [1,8,6,11,4,0,7,10,0,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step72056 : Forces 14 118 12 [1,8,6,0,4,11,7,10,0,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step119090 : Forces 14 118 13 [1,8,6,0,4,0,7,10,11,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step119091 : Forces 14 118 13 [1,8,6,12,4,0,7,10,11,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c99062873103186),(2,p 0x1b6ca52452904473143188),(2,p 0x1b294a1e318a)] ?_
  decide +kernel

theorem step119092 : Forces 14 118 13 [1,8,6,0,4,12,7,10,11,0,0,3,2] [] Required := by
  refine priced 10003 [(667,p 0x6db354914a40a51c78c41852082902),(1333,p 0x1b54a5242908)] ?_
  decide +kernel

theorem step153363 : Forces 14 118 14 [1,8,6,0,4,0,7,10,11,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step153364 : Forces 14 118 14 [1,8,6,13,4,0,7,10,11,12,0,3,2] [] Required := by
  refine collision 2 5 8 10 23 ?_
  decide +kernel

theorem step153365 : Forces 14 118 14 [1,8,6,0,4,13,7,10,11,12,0,3,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step153366 : Forces 14 118 14 [1,8,6,0,4,0,7,10,11,12,13,3,2] [] Required := by
  refine collision 6 9 9 12 28 ?_
  decide +kernel

theorem step119093 : Forces 14 118 13 [1,8,6,0,4,0,7,10,11,12,0,3,2] [] Required := by
  refine splitGap ?_ step153363 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153364⟩, True.intro⟩, step153365⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153366⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119094 : Forces 14 118 13 [1,8,6,0,4,0,7,10,11,0,12,3,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step72057 : Forces 14 118 12 [1,8,6,0,4,0,7,10,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step119090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119091⟩, True.intro⟩, step119092⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119093⟩, step119094⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119095 : Forces 14 118 13 [1,8,6,0,4,0,7,10,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step119096 : Forces 14 118 13 [1,8,6,12,4,0,7,10,0,11,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c99062873103186),(2,p 0x366ad454a4a04a4e4473143188),(2,p 0x1ab59325281e318a)] ?_
  decide +kernel

theorem step153367 : Forces 14 118 14 [1,8,6,0,4,12,7,10,0,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step153368 : Forces 14 118 14 [1,8,6,13,4,12,7,10,0,11,0,3,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step153369 : Forces 14 118 14 [1,8,6,0,4,12,7,10,13,11,0,3,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step153370 : Forces 14 118 14 [1,8,6,0,4,12,7,10,0,11,13,3,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step119097 : Forces 14 118 13 [1,8,6,0,4,12,7,10,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step153367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153368⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153369⟩, True.intro⟩, step153370⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153371 : Forces 14 118 14 [1,8,6,0,4,0,7,10,12,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step153372 : Forces 14 118 14 [1,8,6,13,4,0,7,10,12,11,0,3,2] [] Required := by
  refine collision 2 5 8 10 23 ?_
  decide +kernel

theorem step153373 : Forces 14 118 14 [1,8,6,0,4,13,7,10,12,11,0,3,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step153374 : Forces 14 118 14 [1,8,6,0,4,0,7,10,12,11,13,3,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step119098 : Forces 14 118 13 [1,8,6,0,4,0,7,10,12,11,0,3,2] [] Required := by
  refine splitGap ?_ step153371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153372⟩, True.intro⟩, step153373⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153374⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119099 : Forces 14 118 13 [1,8,6,0,4,0,7,10,0,11,12,3,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step72058 : Forces 14 118 12 [1,8,6,0,4,0,7,10,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step119095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119096⟩, True.intro⟩, step119097⟩, True.intro⟩, True.intro⟩, step119098⟩, True.intro⟩, step119099⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72059 : Forces 14 118 12 [1,8,6,0,4,0,7,10,0,0,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step38105 : Forces 14 118 11 [1,8,6,0,4,0,7,10,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step72054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72055⟩, True.intro⟩, step72056⟩, True.intro⟩, True.intro⟩, step72057⟩, step72058⟩, step72059⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72060 : Forces 14 118 12 [1,8,6,0,4,0,7,0,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step72061 : Forces 14 118 12 [1,8,6,11,4,0,7,0,10,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step72062 : Forces 14 118 12 [1,8,6,0,4,11,7,0,10,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step119100 : Forces 14 118 13 [1,8,6,0,4,0,7,11,10,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step119101 : Forces 14 118 13 [1,8,6,12,4,0,7,11,10,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step119102 : Forces 14 118 13 [1,8,6,0,4,12,7,11,10,0,0,3,2] [] Required := by
  refine priced 10003 [(667,p 0x6db354914a40a51c78c41852082902),(1333,p 0x1b54a5242908)] ?_
  decide +kernel

theorem step153375 : Forces 14 118 14 [1,8,6,0,4,0,7,11,10,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step153376 : Forces 14 118 14 [1,8,6,13,4,0,7,11,10,12,0,3,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step183927 : Forces 14 118 17 [1,8,6,0,4,13,7,11,10,12,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step183928 : Forces 14 118 17 [1,8,6,16,4,13,7,11,10,12,0,3,2] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step183929 : Forces 14 118 17 [1,8,6,0,4,13,7,11,10,12,16,3,2] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step178889 : Forces 14 118 16 [1,8,6,0,4,13,7,11,10,12,0,3,2] [] Required := by
  refine splitGap ?_ step183927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183928⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183929⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170063 : Forces 14 118 15 [1,8,6,0,4,13,7,11,10,12,0,3,2] [] Required := by
  refine advance 0 3 ?_ step178889
  decide +kernel

theorem step153377 : Forces 14 118 14 [1,8,6,0,4,13,7,11,10,12,0,3,2] [] Required := by
  refine advance 1 3 ?_ step170063
  decide +kernel

theorem step153378 : Forces 14 118 14 [1,8,6,0,4,0,7,11,10,12,13,3,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step119103 : Forces 14 118 13 [1,8,6,0,4,0,7,11,10,12,0,3,2] [] Required := by
  refine splitGap ?_ step153375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153376⟩, True.intro⟩, step153377⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153378⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119104 : Forces 14 118 13 [1,8,6,0,4,0,7,11,10,0,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step72063 : Forces 14 118 12 [1,8,6,0,4,0,7,11,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step119100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119101⟩, True.intro⟩, step119102⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119103⟩, step119104⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119105 : Forces 14 118 13 [1,8,6,0,4,0,7,0,10,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step119106 : Forces 14 118 13 [1,8,6,12,4,0,7,0,10,11,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c99062873103186),(2,p 0x1b356a2a4a0e4473143188),(2,p 0x1ab59321071e318a)] ?_
  decide +kernel

theorem step153379 : Forces 14 118 14 [1,8,6,0,4,12,7,0,10,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step153380 : Forces 14 118 14 [1,8,6,13,4,12,7,0,10,11,0,3,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step153381 : Forces 14 118 14 [1,8,6,0,4,12,7,13,10,11,0,3,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step153382 : Forces 14 118 14 [1,8,6,0,4,12,7,0,10,11,13,3,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step119107 : Forces 14 118 13 [1,8,6,0,4,12,7,0,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step153379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153380⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153381⟩, True.intro⟩, True.intro⟩, step153382⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153383 : Forces 14 118 14 [1,8,6,0,4,0,7,12,10,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step153384 : Forces 14 118 14 [1,8,6,13,4,0,7,12,10,11,0,3,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step183930 : Forces 14 118 17 [1,8,6,0,4,13,7,12,10,11,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step183931 : Forces 14 118 17 [1,8,6,16,4,13,7,12,10,11,0,3,2] [] Required := by
  refine collision 3 6 7 10 33 ?_
  decide +kernel

theorem step183932 : Forces 14 118 17 [1,8,6,0,4,13,7,12,10,11,16,3,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step178890 : Forces 14 118 16 [1,8,6,0,4,13,7,12,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step183930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183931⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183932⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170064 : Forces 14 118 15 [1,8,6,0,4,13,7,12,10,11,0,3,2] [] Required := by
  refine advance 0 3 ?_ step178890
  decide +kernel

theorem step153385 : Forces 14 118 14 [1,8,6,0,4,13,7,12,10,11,0,3,2] [] Required := by
  refine advance 1 3 ?_ step170064
  decide +kernel

theorem step153386 : Forces 14 118 14 [1,8,6,0,4,0,7,12,10,11,13,3,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step119108 : Forces 14 118 13 [1,8,6,0,4,0,7,12,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step153383 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153384⟩, True.intro⟩, step153385⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153386⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119109 : Forces 14 118 13 [1,8,6,0,4,0,7,0,10,11,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step72064 : Forces 14 118 12 [1,8,6,0,4,0,7,0,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step119105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119106⟩, True.intro⟩, step119107⟩, True.intro⟩, step119108⟩, True.intro⟩, True.intro⟩, step119109⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72065 : Forces 14 118 12 [1,8,6,0,4,0,7,0,10,0,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step38106 : Forces 14 118 11 [1,8,6,0,4,0,7,0,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step72060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72061⟩, True.intro⟩, step72062⟩, True.intro⟩, step72063⟩, True.intro⟩, step72064⟩, step72065⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72066 : Forces 14 118 12 [1,8,6,0,4,0,7,0,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step72067 : Forces 14 118 12 [1,8,6,11,4,0,7,0,0,10,0,3,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step72068 : Forces 14 118 12 [1,8,6,0,4,11,7,0,0,10,0,3,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step119110 : Forces 14 118 13 [1,8,6,0,4,0,7,11,0,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step119111 : Forces 14 118 13 [1,8,6,12,4,0,7,11,0,10,0,3,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step153387 : Forces 14 118 14 [1,8,6,0,4,12,7,11,0,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step153388 : Forces 14 118 14 [1,8,6,13,4,12,7,11,0,10,0,3,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step153389 : Forces 14 118 14 [1,8,6,0,4,12,7,11,13,10,0,3,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step153390 : Forces 14 118 14 [1,8,6,0,4,12,7,11,0,10,13,3,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step119112 : Forces 14 118 13 [1,8,6,0,4,12,7,11,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step153387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153388⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153389⟩, True.intro⟩, step153390⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153391 : Forces 14 118 14 [1,8,6,0,4,0,7,11,12,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step153392 : Forces 14 118 14 [1,8,6,13,4,0,7,11,12,10,0,3,2] [] Required := by
  refine collision 2 5 7 9 23 ?_
  decide +kernel

theorem step183933 : Forces 14 118 17 [1,8,6,0,4,13,7,11,12,10,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step183934 : Forces 14 118 17 [1,8,6,16,4,13,7,11,12,10,0,3,2] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step183935 : Forces 14 118 17 [1,8,6,0,4,13,7,11,12,10,16,3,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step178891 : Forces 14 118 16 [1,8,6,0,4,13,7,11,12,10,0,3,2] [] Required := by
  refine splitGap ?_ step183933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183934⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183935⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170065 : Forces 14 118 15 [1,8,6,0,4,13,7,11,12,10,0,3,2] [] Required := by
  refine advance 0 3 ?_ step178891
  decide +kernel

theorem step153393 : Forces 14 118 14 [1,8,6,0,4,13,7,11,12,10,0,3,2] [] Required := by
  refine advance 1 3 ?_ step170065
  decide +kernel

theorem step153394 : Forces 14 118 14 [1,8,6,0,4,0,7,11,12,10,13,3,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step119113 : Forces 14 118 13 [1,8,6,0,4,0,7,11,12,10,0,3,2] [] Required := by
  refine splitGap ?_ step153391 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153392⟩, True.intro⟩, step153393⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153394⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119114 : Forces 14 118 13 [1,8,6,0,4,0,7,11,0,10,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step72069 : Forces 14 118 12 [1,8,6,0,4,0,7,11,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step119110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119111⟩, True.intro⟩, step119112⟩, True.intro⟩, True.intro⟩, step119113⟩, True.intro⟩, step119114⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119115 : Forces 14 118 13 [1,8,6,0,4,0,7,0,11,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step119116 : Forces 14 118 13 [1,8,6,12,4,0,7,0,11,10,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c99062873103186),(2,p 0x1b356a2a4a0e4473143188),(2,p 0x1ab59321071e318a)] ?_
  decide +kernel

theorem step153395 : Forces 14 118 14 [1,8,6,0,4,12,7,0,11,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step153396 : Forces 14 118 14 [1,8,6,13,4,12,7,0,11,10,0,3,2] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step185955 : Forces 14 118 18 [1,8,6,0,4,12,7,13,11,10,0,3,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185956 : Forces 14 118 18 [1,8,6,17,4,12,7,13,11,10,0,3,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step185957 : Forces 14 118 18 [1,8,6,0,4,12,7,13,11,10,17,3,2] [] Required := by
  refine collision 6 8 10 12 20 ?_
  decide +kernel

theorem step183936 : Forces 14 118 17 [1,8,6,0,4,12,7,13,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step185955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185956⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185957⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178892 : Forces 14 118 16 [1,8,6,0,4,12,7,13,11,10,0,3,2] [] Required := by
  refine advance 4 6 ?_ step183936
  decide +kernel

theorem step170066 : Forces 14 118 15 [1,8,6,0,4,12,7,13,11,10,0,3,2] [] Required := by
  refine advance 0 3 ?_ step178892
  decide +kernel

theorem step153397 : Forces 14 118 14 [1,8,6,0,4,12,7,13,11,10,0,3,2] [] Required := by
  refine advance 1 3 ?_ step170066
  decide +kernel

theorem step153398 : Forces 14 118 14 [1,8,6,0,4,12,7,0,11,10,13,3,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step119117 : Forces 14 118 13 [1,8,6,0,4,12,7,0,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step153395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153396⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153397⟩, True.intro⟩, True.intro⟩, step153398⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153399 : Forces 14 118 14 [1,8,6,0,4,0,7,12,11,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step153400 : Forces 14 118 14 [1,8,6,13,4,0,7,12,11,10,0,3,2] [] Required := by
  refine collision 2 5 7 9 23 ?_
  decide +kernel

theorem step183937 : Forces 14 118 17 [1,8,6,0,4,13,7,12,11,10,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step183938 : Forces 14 118 17 [1,8,6,16,4,13,7,12,11,10,0,3,2] [] Required := by
  refine collision 3 6 7 10 33 ?_
  decide +kernel

theorem step183939 : Forces 14 118 17 [1,8,6,0,4,13,7,12,11,10,16,3,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step178893 : Forces 14 118 16 [1,8,6,0,4,13,7,12,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step183937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183938⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183939⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170067 : Forces 14 118 15 [1,8,6,0,4,13,7,12,11,10,0,3,2] [] Required := by
  refine advance 0 3 ?_ step178893
  decide +kernel

theorem step153401 : Forces 14 118 14 [1,8,6,0,4,13,7,12,11,10,0,3,2] [] Required := by
  refine advance 1 3 ?_ step170067
  decide +kernel

theorem step153402 : Forces 14 118 14 [1,8,6,0,4,0,7,12,11,10,13,3,2] [] Required := by
  refine collision 7 9 9 11 23 ?_
  decide +kernel

theorem step119118 : Forces 14 118 13 [1,8,6,0,4,0,7,12,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step153399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153400⟩, True.intro⟩, step153401⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153402⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119119 : Forces 14 118 13 [1,8,6,0,4,0,7,0,11,10,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step72070 : Forces 14 118 12 [1,8,6,0,4,0,7,0,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step119115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119116⟩, True.intro⟩, step119117⟩, True.intro⟩, step119118⟩, True.intro⟩, True.intro⟩, step119119⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72071 : Forces 14 118 12 [1,8,6,0,4,0,7,0,0,10,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step38107 : Forces 14 118 11 [1,8,6,0,4,0,7,0,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step72066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72067⟩, True.intro⟩, step72068⟩, True.intro⟩, step72069⟩, step72070⟩, True.intro⟩, step72071⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38108 : Forces 14 118 11 [1,8,6,0,4,0,7,0,0,0,10,3,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step20458 : Forces 14 118 10 [1,8,6,0,4,0,7,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step38102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38103⟩, True.intro⟩, step38104⟩, True.intro⟩, step38105⟩, step38106⟩, step38107⟩, step38108⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10871 : Forces 14 118 9 [1,8,6,0,4,0,7,0,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step20458
  decide +kernel

theorem step10872 : Forces 14 118 9 [1,0,6,8,4,0,7,0,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb6dae520e4c8314398818c3162882),(2,p 0x6db555250722398a18c4122082),(2,p 0x36aa6990838f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step10873 : Forces 14 118 9 [1,0,6,0,4,8,7,0,0,0,0,3,2] [] Required := by
  refine priced 10005 [(219,p 0xdb6dae520e290612828f1c831a3082),(150,p 0xdb6daa520e250612828f1c831a3082),(219,p 0xdb6daa520e250612828f1c83162882),(230,p 0xdb6aaa4a0e210610828b14830e1882),(127,p 0x6db553210710830b14830e1882),(783,p 0xdaaaa2420e10840e1882)] ?_
  decide +kernel

theorem step20459 : Forces 14 118 10 [1,0,6,0,4,0,7,8,0,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f1883162882),(2,p 0xdb6a94940949c88e628d1083122082),(2,p 0x1b55325281e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step20460 : Forces 14 118 10 [1,9,6,0,4,0,7,8,0,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step20461 : Forces 14 118 10 [1,0,6,9,4,0,7,8,0,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step20462 : Forces 14 118 10 [1,0,6,0,4,9,7,8,0,0,0,3,2] [] Required := by
  refine priced 10005 [(52,p 0x6db6cd4a05a4e292614929120831e3882),(62,p 0x6db6cc4a0524e292614929120831e3882),(52,p 0x6db6cc4a0524e292614929120831a3082),(952,p 0x1b6d5292812938d14830e1882),(787,p 0xdaaa92940b10830e1882),(290,p 0x1525290e1882)] ?_
  decide +kernel

theorem step20463 : Forces 14 118 10 [1,0,6,0,4,0,7,8,9,0,0,3,2] [] Required := by
  refine priced 9999 [(357,p 0x6db35491aa40a51c992628f1883162882),(357,p 0x6db354916a40a51c992628f1883162882),(715,p 0x1b54a52478c628b10830e1882)] ?_
  decide +kernel

theorem step20464 : Forces 14 118 10 [1,0,6,0,4,0,7,8,0,9,0,3,2] [] Required := by
  refine priced 10000 [(513,p 0x6cd5a8d96940a49c990628f1883162882),(256,p 0x6cd5a8b94940a49c890628d1483162882),(513,p 0x6cd5a8a94940949c890628b14830e1882)] ?_
  decide +kernel

theorem step20465 : Forces 14 118 10 [1,0,6,0,4,0,7,8,0,0,9,3,2] [] Required := by
  refine priced 8 [(1,p 0x36a92940949c88e628b14830e1882),(1,p 0x2ea92940949c78c628b14830e1882)] ?_
  decide +kernel

theorem step10874 : Forces 14 118 9 [1,0,6,0,4,0,7,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step20459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step20460⟩, True.intro⟩, step20461⟩, True.intro⟩, step20462⟩, True.intro⟩, True.intro⟩, step20463⟩, step20464⟩, step20465⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20466 : Forces 14 118 10 [1,0,6,0,4,0,7,0,8,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c990628f1883162882),(2,p 0xdb6529254941c88e628d1083122082),(2,p 0xd94a51321071e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step72072 : Forces 14 118 12 [1,9,6,0,4,0,7,0,8,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step72073 : Forces 14 118 12 [1,9,6,11,4,0,7,0,8,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step72074 : Forces 14 118 12 [1,9,6,0,4,11,7,0,8,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step119120 : Forces 14 118 13 [1,9,6,0,4,0,7,11,8,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step119121 : Forces 14 118 13 [1,9,6,12,4,0,7,11,8,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step119122 : Forces 14 118 13 [1,9,6,0,4,12,7,11,8,0,0,3,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step119123 : Forces 14 118 13 [1,9,6,0,4,0,7,11,8,12,0,3,2] [] Required := by
  refine priced 10003 [(323,p 0xd9ab50d5a462d04c931478c41852082902),(322,p 0xd9ab50d5a45ad04c931478c41852082902),(323,p 0xd9ab50d5a45ad04c931468a41852082902)] ?_
  decide +kernel

theorem step119124 : Forces 14 118 13 [1,9,6,0,4,0,7,11,8,0,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step72075 : Forces 14 118 12 [1,9,6,0,4,0,7,11,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step119120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119121⟩, True.intro⟩, step119122⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119123⟩, step119124⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119125 : Forces 14 118 13 [1,9,6,0,4,0,7,0,8,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step119126 : Forces 14 118 13 [1,9,6,12,4,0,7,0,8,11,0,3,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step119127 : Forces 14 118 13 [1,9,6,0,4,12,7,0,8,11,0,3,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step119128 : Forces 14 118 13 [1,9,6,0,4,0,7,12,8,11,0,3,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step119129 : Forces 14 118 13 [1,9,6,0,4,0,7,0,8,11,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step72076 : Forces 14 118 12 [1,9,6,0,4,0,7,0,8,11,0,3,2] [] Required := by
  refine splitGap ?_ step119125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119126⟩, True.intro⟩, step119127⟩, True.intro⟩, step119128⟩, True.intro⟩, True.intro⟩, step119129⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72077 : Forces 14 118 12 [1,9,6,0,4,0,7,0,8,0,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step38109 : Forces 14 118 11 [1,9,6,0,4,0,7,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step72072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72073⟩, True.intro⟩, step72074⟩, True.intro⟩, step72075⟩, True.intro⟩, step72076⟩, step72077⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20467 : Forces 14 118 10 [1,9,6,0,4,0,7,0,8,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step38109
  decide +kernel

theorem step20468 : Forces 14 118 10 [1,0,6,9,4,0,7,0,8,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c8314398818c3162882),(2,p 0x36d94a495250722398a18c4122082),(2,p 0x6ca528990838f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step20469 : Forces 14 118 10 [1,0,6,0,4,9,7,0,8,0,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0x6db35492a520e250612828f1883162882),(417,p 0x1b54a524990838910830e1882),(417,p 0xdaa529221080e1882)] ?_
  decide +kernel

theorem step20470 : Forces 14 118 10 [1,0,6,0,4,0,7,9,8,0,0,3,2] [] Required := by
  refine priced 9999 [(357,p 0x6db35491aa40a51c992628f1883162882),(357,p 0x6db354916a40a51c992628f1883162882),(715,p 0x1b54a52478c628b10830e1882)] ?_
  decide +kernel

theorem step20471 : Forces 14 118 10 [1,0,6,0,4,0,7,0,8,9,0,3,2] [] Required := by
  refine priced 9999 [(952,p 0x6cd5a86ad254a41c990628d1883162882),(477,p 0x1ab59321071e318a10840e1882)] ?_
  decide +kernel

theorem step20472 : Forces 14 118 10 [1,0,6,0,4,0,7,0,8,0,9,3,2] [] Required := by
  refine priced 8 [(1,p 0x3652924c941c78e628b14830e1882),(1,p 0x2e52924c941c78e628b14830e1882)] ?_
  decide +kernel

theorem step10875 : Forces 14 118 9 [1,0,6,0,4,0,7,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step20466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step20467⟩, True.intro⟩, step20468⟩, True.intro⟩, step20469⟩, True.intro⟩, step20470⟩, True.intro⟩, step20471⟩, step20472⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20473 : Forces 14 118 10 [1,0,6,0,4,0,7,0,0,8,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c990628f1883162882),(2,p 0xd9ab51554941c88e628d1083122082),(2,p 0x6ad64d321071e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step72078 : Forces 14 118 12 [1,9,6,0,4,0,7,0,0,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step72079 : Forces 14 118 12 [1,9,6,11,4,0,7,0,0,8,0,3,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step72080 : Forces 14 118 12 [1,9,6,0,4,11,7,0,0,8,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step119130 : Forces 14 118 13 [1,9,6,0,4,0,7,11,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step119131 : Forces 14 118 13 [1,9,6,12,4,0,7,11,0,8,0,3,2] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step119132 : Forces 14 118 13 [1,9,6,0,4,12,7,11,0,8,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step153403 : Forces 14 118 14 [1,9,6,0,4,0,7,11,12,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step153404 : Forces 14 118 14 [1,9,6,13,4,0,7,11,12,8,0,3,2] [] Required := by
  refine collision 2 5 7 9 23 ?_
  decide +kernel

theorem step153405 : Forces 14 118 14 [1,9,6,0,4,13,7,11,12,8,0,3,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step153406 : Forces 14 118 14 [1,9,6,0,4,0,7,11,12,8,13,3,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step119133 : Forces 14 118 13 [1,9,6,0,4,0,7,11,12,8,0,3,2] [] Required := by
  refine splitGap ?_ step153403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153404⟩, True.intro⟩, step153405⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153406⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119134 : Forces 14 118 13 [1,9,6,0,4,0,7,11,0,8,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step72081 : Forces 14 118 12 [1,9,6,0,4,0,7,11,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step119130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119131⟩, True.intro⟩, step119132⟩, True.intro⟩, True.intro⟩, step119133⟩, True.intro⟩, step119134⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119135 : Forces 14 118 13 [1,9,6,0,4,0,7,0,11,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step119136 : Forces 14 118 13 [1,9,6,12,4,0,7,0,11,8,0,3,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step119137 : Forces 14 118 13 [1,9,6,0,4,12,7,0,11,8,0,3,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step119138 : Forces 14 118 13 [1,9,6,0,4,0,7,12,11,8,0,3,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step119139 : Forces 14 118 13 [1,9,6,0,4,0,7,0,11,8,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step72082 : Forces 14 118 12 [1,9,6,0,4,0,7,0,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step119135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119136⟩, True.intro⟩, step119137⟩, True.intro⟩, step119138⟩, True.intro⟩, True.intro⟩, step119139⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72083 : Forces 14 118 12 [1,9,6,0,4,0,7,0,0,8,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step38110 : Forces 14 118 11 [1,9,6,0,4,0,7,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step72078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72079⟩, True.intro⟩, step72080⟩, True.intro⟩, step72081⟩, step72082⟩, True.intro⟩, step72083⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20474 : Forces 14 118 10 [1,9,6,0,4,0,7,0,0,8,0,3,2] [] Required := by
  refine advance 0 2 ?_ step38110
  decide +kernel

theorem step20475 : Forces 14 118 10 [1,0,6,9,4,0,7,0,0,8,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c8314398818c3162882),(2,p 0x366ad4555250722398a18c4122082),(2,p 0x356b26990838f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step20476 : Forces 14 118 10 [1,0,6,0,4,9,7,0,0,8,0,3,2] [] Required := by
  refine priced 10002 [(208,p 0x6cd5a8db2520e290612828f1c831a3082),(209,p 0x6cd5a8dae520e290612828f1c831a3082),(208,p 0x6cd5a8daa520e250610828f1883162882),(625,p 0x366ad4553210710830b10830e1882),(417,p 0x1321080e1882)] ?_
  decide +kernel

theorem step20477 : Forces 14 118 10 [1,0,6,0,4,0,7,9,0,8,0,3,2] [] Required := by
  refine priced 10000 [(513,p 0x6cd5a8d96940a49c990628f1883162882),(256,p 0x6cd5a8b94940a49c890628d1483162882),(513,p 0x6cd5a8a94940949c890628b14830e1882)] ?_
  decide +kernel

theorem step20478 : Forces 14 118 10 [1,0,6,0,4,0,7,0,9,8,0,3,2] [] Required := by
  refine priced 9998 [(690,p 0x6cd5a86ad25ca41c990628f1883162882),(344,p 0x6cd5a86ad254a41c990628d1483122082),(345,p 0x18c60a1082)] ?_
  decide +kernel

theorem step20479 : Forces 14 118 10 [1,0,6,0,4,0,7,0,0,8,9,3,2] [] Required := by
  refine priced 10002 [(30,p 0x1b6ca41ca92628f1c831a3082),(31,p 0x1b5ca41ca92628f1c831a3082),(427,p 0x1b54a41c990628d1883162882),(183,p 0x1954941c990628d1883162882),(183,p 0x1554941c890628b1483122082),(122,p 0x1554941c88e628b1483122082),(609,p 0x154c841c78c628910830e1882),(61,p 0x26421018c60e1882)] ?_
  decide +kernel

theorem step10876 : Forces 14 118 9 [1,0,6,0,4,0,7,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step20473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step20474⟩, True.intro⟩, step20475⟩, True.intro⟩, step20476⟩, True.intro⟩, step20477⟩, step20478⟩, True.intro⟩, step20479⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10877 : Forces 14 118 9 [1,0,6,0,4,0,7,0,0,0,8,3,2] [] Required := by
  refine priced 10002 [(455,p 0x6db5ca41c990628f1883162882),(681,p 0x6d54c941c78e628b14830e1882),(682,p 0x5d34c841c78c628b10830e1882),(227,p 0x154d321071e318a10840e1882)] ?_
  decide +kernel

theorem step4641 : Forces 14 118 8 [1,0,6,0,4,0,7,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step10870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step10871⟩, True.intro⟩, step10872⟩, True.intro⟩, step10873⟩, True.intro⟩, step10874⟩, step10875⟩, step10876⟩, step10877⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
