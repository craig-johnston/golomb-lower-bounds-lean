import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step11279 : Forces 14 118 9 [1,0,7,0,6,0,4,0,0,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c990628f1883162882),(2,p 0x1b6d554941c88e628d1083122082),(2,p 0x6d54d321071e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step39458 : Forces 14 118 11 [1,8,7,0,6,0,4,0,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e4c831478c41852082902),(2,p 0xdb6aaa4a0e44731468841842082102),(2,p 0xdaa9a6420e3c63142108)] ?_
  decide +kernel

theorem step39459 : Forces 14 118 11 [1,8,7,10,6,0,4,0,0,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step39460 : Forces 14 118 11 [1,8,7,0,6,10,4,0,0,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step75341 : Forces 14 118 12 [1,8,7,0,6,0,4,10,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step75342 : Forces 14 118 12 [1,8,7,11,6,0,4,10,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c99062873103186),(2,p 0x6db54a4a04a4e4473143188),(2,p 0x1b55325281e318a)] ?_
  decide +kernel

theorem step75343 : Forces 14 118 12 [1,8,7,0,6,11,4,10,0,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step122926 : Forces 14 118 13 [1,8,7,0,6,0,4,10,11,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step122927 : Forces 14 118 13 [1,8,7,12,6,0,4,10,11,0,0,3,2] [] Required := by
  refine collision 2 5 6 9 25 ?_
  decide +kernel

theorem step122928 : Forces 14 118 13 [1,8,7,0,6,12,4,10,11,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step155619 : Forces 14 118 14 [1,8,7,0,6,0,4,10,11,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step155620 : Forces 14 118 14 [1,8,7,13,6,0,4,10,11,12,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a099062873103186),(2,p 0x366ad44473143188),(2,p 0x356b1e318a)] ?_
  decide +kernel

theorem step155621 : Forces 14 118 14 [1,8,7,0,6,13,4,10,11,12,0,3,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step155622 : Forces 14 118 14 [1,8,7,0,6,0,4,10,11,12,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step122929 : Forces 14 118 13 [1,8,7,0,6,0,4,10,11,12,0,3,2] [] Required := by
  refine splitGap ?_ step155619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155620⟩, True.intro⟩, step155621⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155622⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122930 : Forces 14 118 13 [1,8,7,0,6,0,4,10,11,0,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step75344 : Forces 14 118 12 [1,8,7,0,6,0,4,10,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step122926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122927⟩, True.intro⟩, step122928⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122929⟩, step122930⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122931 : Forces 14 118 13 [1,8,7,0,6,0,4,10,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step122932 : Forces 14 118 13 [1,8,7,12,6,0,4,10,0,11,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c99062873103186),(2,p 0x366ad454a4a04a4e4473143188),(2,p 0x1ab59325281e318a)] ?_
  decide +kernel

theorem step122933 : Forces 14 118 13 [1,8,7,0,6,12,4,10,0,11,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step155623 : Forces 14 118 14 [1,8,7,0,6,0,4,10,12,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step155624 : Forces 14 118 14 [1,8,7,13,6,0,4,10,12,11,0,3,2] [] Required := by
  refine collision 2 5 6 9 26 ?_
  decide +kernel

theorem step155625 : Forces 14 118 14 [1,8,7,0,6,13,4,10,12,11,0,3,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step155626 : Forces 14 118 14 [1,8,7,0,6,0,4,10,12,11,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step122934 : Forces 14 118 13 [1,8,7,0,6,0,4,10,12,11,0,3,2] [] Required := by
  refine splitGap ?_ step155623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155624⟩, True.intro⟩, step155625⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155626⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122935 : Forces 14 118 13 [1,8,7,0,6,0,4,10,0,11,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step75345 : Forces 14 118 12 [1,8,7,0,6,0,4,10,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step122931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122932⟩, True.intro⟩, step122933⟩, True.intro⟩, True.intro⟩, step122934⟩, True.intro⟩, step122935⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75346 : Forces 14 118 12 [1,8,7,0,6,0,4,10,0,0,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step39461 : Forces 14 118 11 [1,8,7,0,6,0,4,10,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step75341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75342⟩, True.intro⟩, step75343⟩, True.intro⟩, True.intro⟩, step75344⟩, step75345⟩, step75346⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75347 : Forces 14 118 12 [1,8,7,0,6,0,4,0,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step75348 : Forces 14 118 12 [1,8,7,11,6,0,4,0,10,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step75349 : Forces 14 118 12 [1,8,7,0,6,11,4,0,10,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step75350 : Forces 14 118 12 [1,8,7,0,6,0,4,11,10,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step122936 : Forces 14 118 13 [1,8,7,0,6,0,4,0,10,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step122937 : Forces 14 118 13 [1,8,7,12,6,0,4,0,10,11,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c99062873103186),(2,p 0x1b356a2a4a0e4473143188),(2,p 0x1ab59321071e318a)] ?_
  decide +kernel

theorem step122938 : Forces 14 118 13 [1,8,7,0,6,12,4,0,10,11,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step122939 : Forces 14 118 13 [1,8,7,0,6,0,4,12,10,11,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step122940 : Forces 14 118 13 [1,8,7,0,6,0,4,0,10,11,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step75351 : Forces 14 118 12 [1,8,7,0,6,0,4,0,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step122936 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122937⟩, True.intro⟩, step122938⟩, True.intro⟩, step122939⟩, True.intro⟩, True.intro⟩, step122940⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75352 : Forces 14 118 12 [1,8,7,0,6,0,4,0,10,0,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step39462 : Forces 14 118 11 [1,8,7,0,6,0,4,0,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step75347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75348⟩, True.intro⟩, step75349⟩, True.intro⟩, step75350⟩, True.intro⟩, step75351⟩, step75352⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75353 : Forces 14 118 12 [1,8,7,0,6,0,4,0,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step75354 : Forces 14 118 12 [1,8,7,11,6,0,4,0,0,10,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c99062873103186),(2,p 0x6cd5a8aaa4a0e4473143188),(2,p 0x6ad64d321071e318a)] ?_
  decide +kernel

theorem step75355 : Forces 14 118 12 [1,8,7,0,6,11,4,0,0,10,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step75356 : Forces 14 118 12 [1,8,7,0,6,0,4,11,0,10,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step122941 : Forces 14 118 13 [1,8,7,0,6,0,4,0,11,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step122942 : Forces 14 118 13 [1,8,7,12,6,0,4,0,11,10,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c99062873103186),(2,p 0x1b356a2a4a0e4473143188),(2,p 0x1ab59321071e318a)] ?_
  decide +kernel

theorem step122943 : Forces 14 118 13 [1,8,7,0,6,12,4,0,11,10,0,3,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step122944 : Forces 14 118 13 [1,8,7,0,6,0,4,12,11,10,0,3,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step122945 : Forces 14 118 13 [1,8,7,0,6,0,4,0,11,10,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step75357 : Forces 14 118 12 [1,8,7,0,6,0,4,0,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step122941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122942⟩, True.intro⟩, step122943⟩, True.intro⟩, step122944⟩, True.intro⟩, True.intro⟩, step122945⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75358 : Forces 14 118 12 [1,8,7,0,6,0,4,0,0,10,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step39463 : Forces 14 118 11 [1,8,7,0,6,0,4,0,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step75353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75354⟩, True.intro⟩, step75355⟩, True.intro⟩, step75356⟩, step75357⟩, True.intro⟩, step75358⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39464 : Forces 14 118 11 [1,8,7,0,6,0,4,0,0,0,10,3,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step21177 : Forces 14 118 10 [1,8,7,0,6,0,4,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step39458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39459⟩, True.intro⟩, step39460⟩, True.intro⟩, step39461⟩, step39462⟩, step39463⟩, step39464⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11280 : Forces 14 118 9 [1,8,7,0,6,0,4,0,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step21177
  decide +kernel

theorem step11281 : Forces 14 118 9 [1,0,7,8,6,0,4,0,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb6dae520e4c8314398818c3162882),(2,p 0x6db555250722398a18c4122082),(2,p 0x36aa6990838f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step11282 : Forces 14 118 9 [1,0,7,0,6,8,4,0,0,0,0,3,2] [] Required := by
  refine priced 10005 [(219,p 0xdb6dae520e290612828f1c831a3082),(150,p 0xdb6daa520e250612828f1c831a3082),(219,p 0xdb6daa520e250612828f1c83162882),(230,p 0xdb6aaa4a0e210610828b14830e1882),(127,p 0x6db553210710830b14830e1882),(783,p 0xdaaaa2420e10840e1882)] ?_
  decide +kernel

theorem step21178 : Forces 14 118 10 [1,0,7,0,6,0,4,8,0,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f1883162882),(2,p 0xdb6a94940949c88e628d1083122082),(2,p 0x1b55325281e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step75359 : Forces 14 118 12 [1,9,7,0,6,0,4,8,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step75360 : Forces 14 118 12 [1,9,7,11,6,0,4,8,0,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step75361 : Forces 14 118 12 [1,9,7,0,6,11,4,8,0,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step155627 : Forces 14 118 14 [1,9,7,0,6,0,4,8,11,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step155628 : Forces 14 118 14 [1,9,7,13,6,0,4,8,11,0,0,3,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step155629 : Forces 14 118 14 [1,9,7,0,6,13,4,8,11,0,0,3,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step155630 : Forces 14 118 14 [1,9,7,0,6,0,4,8,11,13,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x366ad444831458a41842082102)] ?_
  decide +kernel

theorem step155631 : Forces 14 118 14 [1,9,7,0,6,0,4,8,11,0,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step122946 : Forces 14 118 13 [1,9,7,0,6,0,4,8,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step155627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155628⟩, True.intro⟩, step155629⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155630⟩, step155631⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75362 : Forces 14 118 12 [1,9,7,0,6,0,4,8,11,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step122946
  decide +kernel

theorem step75363 : Forces 14 118 12 [1,9,7,0,6,0,4,8,0,11,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a0524e44831458a41842082102)] ?_
  decide +kernel

theorem step75364 : Forces 14 118 12 [1,9,7,0,6,0,4,8,0,0,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step39465 : Forces 14 118 11 [1,9,7,0,6,0,4,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step75359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75360⟩, True.intro⟩, step75361⟩, True.intro⟩, True.intro⟩, step75362⟩, step75363⟩, step75364⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21179 : Forces 14 118 10 [1,9,7,0,6,0,4,8,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step39465
  decide +kernel

theorem step21180 : Forces 14 118 10 [1,0,7,9,6,0,4,8,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398818c3162882),(2,p 0x36daa5250252722398a18c4122082),(2,p 0xdaa992940f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step21181 : Forces 14 118 10 [1,0,7,0,6,9,4,8,0,0,0,3,2] [] Required := by
  refine priced 10005 [(52,p 0x6db6cd4a05a4e292614929120831e3882),(62,p 0x6db6cc4a0524e292614929120831e3882),(52,p 0x6db6cc4a0524e292614929120831a3082),(952,p 0x1b6d5292812938d14830e1882),(787,p 0xdaaa92940b10830e1882),(290,p 0x1525290e1882)] ?_
  decide +kernel

theorem step21182 : Forces 14 118 10 [1,0,7,0,6,0,4,8,9,0,0,3,2] [] Required := by
  refine priced 9999 [(357,p 0x6db35491aa40a51c992628f1883162882),(357,p 0x6db354916a40a51c992628f1883162882),(715,p 0x1b54a52478c628b10830e1882)] ?_
  decide +kernel

theorem step21183 : Forces 14 118 10 [1,0,7,0,6,0,4,8,0,9,0,3,2] [] Required := by
  refine priced 10000 [(513,p 0x6cd5a8d96940a49c990628f1883162882),(256,p 0x6cd5a8b94940a49c890628d1483162882),(513,p 0x6cd5a8a94940949c890628b14830e1882)] ?_
  decide +kernel

theorem step21184 : Forces 14 118 10 [1,0,7,0,6,0,4,8,0,0,9,3,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step11283 : Forces 14 118 9 [1,0,7,0,6,0,4,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step21178 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step21179⟩, True.intro⟩, step21180⟩, True.intro⟩, step21181⟩, True.intro⟩, True.intro⟩, step21182⟩, step21183⟩, step21184⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21185 : Forces 14 118 10 [1,0,7,0,6,0,4,0,8,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c990628f1883162882),(2,p 0xdb6529254941c88e628d1083122082),(2,p 0xd94a51321071e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step75365 : Forces 14 118 12 [1,9,7,0,6,0,4,0,8,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step75366 : Forces 14 118 12 [1,9,7,11,6,0,4,0,8,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step75367 : Forces 14 118 12 [1,9,7,0,6,11,4,0,8,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step75368 : Forces 14 118 12 [1,9,7,0,6,0,4,11,8,0,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0x36d9aa48a520528e4c831468a41852082902),(834,p 0x36a94a48f1cc5162106)] ?_
  decide +kernel

theorem step75369 : Forces 14 118 12 [1,9,7,0,6,0,4,0,8,11,0,3,2] [] Required := by
  refine priced 10002 [(132,p 0x366ad435692a520e4c931478c41852082902),(657,p 0x366ad435692a520e4c831478a41852082902),(264,p 0x366ad435692a520e4c831468a41842082102),(131,p 0x1b2d6a26420e3c73142108)] ?_
  decide +kernel

theorem step75370 : Forces 14 118 12 [1,9,7,0,6,0,4,0,8,0,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step39466 : Forces 14 118 11 [1,9,7,0,6,0,4,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step75365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75366⟩, True.intro⟩, step75367⟩, True.intro⟩, step75368⟩, True.intro⟩, step75369⟩, step75370⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21186 : Forces 14 118 10 [1,9,7,0,6,0,4,0,8,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step39466
  decide +kernel

theorem step21187 : Forces 14 118 10 [1,0,7,9,6,0,4,0,8,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c8314398818c3162882),(2,p 0x36d94a495250722398a18c4122082),(2,p 0x6ca528990838f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step21188 : Forces 14 118 10 [1,0,7,0,6,9,4,0,8,0,0,3,2] [] Required := by
  refine priced 10000 [(833,p 0x6db35492a520e250612828f1883162882),(417,p 0x1b54a524990838910830e1882),(417,p 0xdaa529221080e1882)] ?_
  decide +kernel

theorem step21189 : Forces 14 118 10 [1,0,7,0,6,0,4,9,8,0,0,3,2] [] Required := by
  refine priced 9999 [(357,p 0x6db35491aa40a51c992628f1883162882),(357,p 0x6db354916a40a51c992628f1883162882),(715,p 0x1b54a52478c628b10830e1882)] ?_
  decide +kernel

theorem step21190 : Forces 14 118 10 [1,0,7,0,6,0,4,0,8,9,0,3,2] [] Required := by
  refine priced 9998 [(690,p 0x6cd5a86ad25ca41c990628f1883162882),(344,p 0x6cd5a86ad254a41c990628d1483122082),(345,p 0x18c60a1082)] ?_
  decide +kernel

theorem step21191 : Forces 14 118 10 [1,0,7,0,6,0,4,0,8,0,9,3,2] [] Required := by
  refine priced 8 [(1,p 0x3652924c941c78e628b14830e1882),(1,p 0x2e52924c941c78e628b14830e1882)] ?_
  decide +kernel

theorem step11284 : Forces 14 118 9 [1,0,7,0,6,0,4,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step21185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step21186⟩, True.intro⟩, step21187⟩, True.intro⟩, step21188⟩, True.intro⟩, step21189⟩, True.intro⟩, step21190⟩, step21191⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21192 : Forces 14 118 10 [1,0,7,0,6,0,4,0,0,8,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c990628f1883162882),(2,p 0xd9ab51554941c88e628d1083122082),(2,p 0x6ad64d321071e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step75371 : Forces 14 118 12 [1,9,7,0,6,0,4,0,0,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step75372 : Forces 14 118 12 [1,9,7,11,6,0,4,0,0,8,0,3,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step75373 : Forces 14 118 12 [1,9,7,0,6,11,4,0,0,8,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step122947 : Forces 14 118 13 [1,9,7,0,6,0,4,11,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step122948 : Forces 14 118 13 [1,9,7,12,6,0,4,11,0,8,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c99062873103186),(2,p 0x366ad454a4a04a4e4473143188),(2,p 0x1ab59325281e318a)] ?_
  decide +kernel

theorem step122949 : Forces 14 118 13 [1,9,7,0,6,12,4,11,0,8,0,3,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step122950 : Forces 14 118 13 [1,9,7,0,6,0,4,11,12,8,0,3,2] [] Required := by
  refine priced 9996 [(123,p 0x1b356a1ab48d5a06ace54a31488e41862083102),(741,p 0x6cd5a86ad24c831478a41852082902),(247,p 0xd9ab5111cc5162106)] ?_
  decide +kernel

theorem step122951 : Forces 14 118 13 [1,9,7,0,6,0,4,11,0,8,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step75374 : Forces 14 118 12 [1,9,7,0,6,0,4,11,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step122947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122948⟩, True.intro⟩, step122949⟩, True.intro⟩, True.intro⟩, step122950⟩, True.intro⟩, step122951⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75375 : Forces 14 118 12 [1,9,7,0,6,0,4,0,11,8,0,3,2] [] Required := by
  refine priced 10002 [(132,p 0x366ad435692a520e4c931478c41852082902),(657,p 0x366ad435692a520e4c831478a41852082902),(264,p 0x366ad435692a520e4c831468a41842082102),(131,p 0x1b2d6a26420e3c73142108)] ?_
  decide +kernel

theorem step75376 : Forces 14 118 12 [1,9,7,0,6,0,4,0,0,8,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step39467 : Forces 14 118 11 [1,9,7,0,6,0,4,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step75371 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75372⟩, True.intro⟩, step75373⟩, True.intro⟩, step75374⟩, step75375⟩, True.intro⟩, step75376⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21193 : Forces 14 118 10 [1,9,7,0,6,0,4,0,0,8,0,3,2] [] Required := by
  refine advance 0 2 ?_ step39467
  decide +kernel

theorem step21194 : Forces 14 118 10 [1,0,7,9,6,0,4,0,0,8,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c8314398818c3162882),(2,p 0x366ad4555250722398a18c4122082),(2,p 0x356b26990838f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step21195 : Forces 14 118 10 [1,0,7,0,6,9,4,0,0,8,0,3,2] [] Required := by
  refine priced 10002 [(208,p 0x6cd5a8db2520e290612828f1c831a3082),(209,p 0x6cd5a8dae520e290612828f1c831a3082),(208,p 0x6cd5a8daa520e250610828f1883162882),(625,p 0x366ad4553210710830b10830e1882),(417,p 0x1321080e1882)] ?_
  decide +kernel

theorem step21196 : Forces 14 118 10 [1,0,7,0,6,0,4,9,0,8,0,3,2] [] Required := by
  refine priced 10000 [(513,p 0x6cd5a8d96940a49c990628f1883162882),(256,p 0x6cd5a8b94940a49c890628d1483162882),(513,p 0x6cd5a8a94940949c890628b14830e1882)] ?_
  decide +kernel

theorem step21197 : Forces 14 118 10 [1,0,7,0,6,0,4,0,9,8,0,3,2] [] Required := by
  refine priced 9998 [(690,p 0x6cd5a86ad25ca41c990628f1883162882),(344,p 0x6cd5a86ad254a41c990628d1483122082),(345,p 0x18c60a1082)] ?_
  decide +kernel

theorem step21198 : Forces 14 118 10 [1,0,7,0,6,0,4,0,0,8,9,3,2] [] Required := by
  refine priced 10001 [(714,p 0x1b54a41c990628f1483162882),(357,p 0x154c941c88e628b1083122082),(358,p 0x154c941c88e628b10830e1882),(357,p 0xa1082)] ?_
  decide +kernel

theorem step11285 : Forces 14 118 9 [1,0,7,0,6,0,4,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step21192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step21193⟩, True.intro⟩, step21194⟩, True.intro⟩, step21195⟩, True.intro⟩, step21196⟩, step21197⟩, True.intro⟩, step21198⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11286 : Forces 14 118 9 [1,0,7,0,6,0,4,0,0,0,8,3,2] [] Required := by
  refine priced 10000 [(294,p 0x6db54a41c990628f1483162882),(294,p 0x6d54c941c88e628b1483122082),(588,p 0x6d54c941c78e628b14830e1882),(295,p 0x5d54c941c78e628b14830e1882),(588,p 0x5d54c941c78e628b10830e1882)] ?_
  decide +kernel

theorem step4785 : Forces 14 118 8 [1,0,7,0,6,0,4,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step11279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11280⟩, True.intro⟩, step11281⟩, True.intro⟩, step11282⟩, True.intro⟩, step11283⟩, step11284⟩, step11285⟩, step11286⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4786 : Forces 14 118 8 [1,0,0,7,6,0,4,0,0,0,0,3,2] [] Required := by
  refine priced 10003 [(65,p 0x1b6db5ca41c99062883106962882),(679,p 0x1b6db5ca41c99062873106962882),(65,p 0x1b6d954a41c99062873105962882),(97,p 0x1b6d554941c89062873105962882),(33,p 0x1b6d54c941c89062873105962882),(97,p 0x1b6d54c941c89062873105922082),(97,p 0x356b26890838631838a1082),(32,p 0x1ab59344841c38a1082),(97,p 0x6ad64d121070a1082)] ?_
  decide +kernel

theorem step4787 : Forces 14 118 8 [1,0,0,0,6,7,4,0,0,0,0,3,2] [] Required := by
  refine priced 9998 [(288,p 0x1b6db54a41c520c25052279a3082),(168,p 0x1b6db54a41c520c25051e6962882),(288,p 0x1b6db54941c4a0c25051e6962882),(7,p 0x1b6d54c841c420c21051a48e1882),(204,p 0x1b6d54c841c420c21051a38e1882),(7,p 0x6db55121071a38e1882),(997,p 0x6554c842038a1082),(35,p 0x14a50842038a1082),(267,p 0x294a0a1082)] ?_
  decide +kernel

theorem step11287 : Forces 14 118 9 [1,0,0,0,6,0,4,7,0,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6db2d2814939320c51e6962882),(2,p 0x1b6d529281293911cc51a4922082),(2,p 0xdaa992940f18c51238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step39468 : Forces 14 118 11 [1,8,0,0,6,0,4,7,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f34518828c2),(2,p 0xdb6a94940949c88e628d24418820c2),(2,p 0x6d54c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step122952 : Forces 14 118 13 [1,8,10,0,6,0,4,7,0,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step122953 : Forces 14 118 13 [1,8,10,12,6,0,4,7,0,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step122954 : Forces 14 118 13 [1,8,10,0,6,12,4,7,0,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step122955 : Forces 14 118 13 [1,8,10,0,6,0,4,7,12,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step122956 : Forces 14 118 13 [1,8,10,0,6,0,4,7,0,12,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a0524e44831458a41842082102)] ?_
  decide +kernel

theorem step155632 : Forces 14 118 14 [1,8,10,0,6,0,4,7,0,0,12,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c831478c41852082902),(2,p 0x1b54a4a04a4e44731468841842082102),(2,p 0xaa64a503c63142108)] ?_
  decide +kernel

theorem step155633 : Forces 14 118 14 [1,8,10,13,6,0,4,7,0,0,12,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step155634 : Forces 14 118 14 [1,8,10,0,6,13,4,7,0,0,12,3,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step171236 : Forces 14 118 15 [1,8,10,0,6,0,4,7,13,0,12,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c831478c41852082902),(2,p 0x6ca524529044731468841842082102),(2,p 0x52943c63142108)] ?_
  decide +kernel

theorem step171237 : Forces 14 118 15 [1,8,10,14,6,0,4,7,13,0,12,3,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step171238 : Forces 14 118 15 [1,8,10,0,6,14,4,7,13,0,12,3,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step184278 : Forces 14 118 17 [1,8,10,0,6,0,4,7,13,14,12,3,2] [16] Required := by
  refine priced 58 [(4,p 0x4c831478c41852082902),(2,p 0x44731468841842082102),(2,p 0x3c63142108)] ?_
  decide +kernel

theorem step184279 : Forces 14 118 17 [1,8,10,16,6,0,4,7,13,14,12,3,2] [] Required := by
  refine collision 2 4 9 11 26 ?_
  decide +kernel

theorem step184280 : Forces 14 118 17 [1,8,10,0,6,16,4,7,13,14,12,3,2] [] Required := by
  refine collision 4 7 9 11 26 ?_
  decide +kernel

theorem step179595 : Forces 14 118 16 [1,8,10,0,6,0,4,7,13,14,12,3,2] [] Required := by
  refine splitGap ?_ step184278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step184279⟩, True.intro⟩, step184280⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171239 : Forces 14 118 15 [1,8,10,0,6,0,4,7,13,14,12,3,2] [] Required := by
  refine advance 10 12 ?_ step179595
  decide +kernel

theorem step155635 : Forces 14 118 14 [1,8,10,0,6,0,4,7,13,0,12,3,2] [] Required := by
  refine splitGap ?_ step171236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171237⟩, True.intro⟩, step171238⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171239⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171240 : Forces 14 118 15 [1,8,10,0,6,0,4,7,0,13,12,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c831478c41852082902),(2,p 0x54a4a04a4e44731468841842082102),(2,p 0x264a503c63142108)] ?_
  decide +kernel

theorem step171241 : Forces 14 118 15 [1,8,10,14,6,0,4,7,0,13,12,3,2] [] Required := by
  refine collision 2 5 9 13 30 ?_
  decide +kernel

theorem step171242 : Forces 14 118 15 [1,8,10,0,6,14,4,7,0,13,12,3,2] [] Required := by
  refine collision 5 8 9 11 25 ?_
  decide +kernel

theorem step171243 : Forces 14 118 15 [1,8,10,0,6,0,4,7,14,13,12,3,2] [] Required := by
  refine collision 6 9 9 11 25 ?_
  decide +kernel

theorem step155636 : Forces 14 118 14 [1,8,10,0,6,0,4,7,0,13,12,3,2] [] Required := by
  refine splitGap ?_ step171240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171241⟩, True.intro⟩, step171242⟩, True.intro⟩, True.intro⟩, step171243⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122957 : Forces 14 118 13 [1,8,10,0,6,0,4,7,0,0,12,3,2] [] Required := by
  refine splitGap ?_ step155632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155633⟩, True.intro⟩, step155634⟩, True.intro⟩, True.intro⟩, step155635⟩, step155636⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75377 : Forces 14 118 12 [1,8,10,0,6,0,4,7,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step122952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122953⟩, True.intro⟩, step122954⟩, True.intro⟩, True.intro⟩, step122955⟩, step122956⟩, step122957⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39469 : Forces 14 118 11 [1,8,10,0,6,0,4,7,0,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step75377
  decide +kernel

theorem step39470 : Forces 14 118 11 [1,8,0,10,6,0,4,7,0,0,0,3,2] [] Required := by
  refine priced 9997 [(71,p 0x6db6cd4a05a4e4c831441882c518828c2),(643,p 0x6db64a4a0524e4c831441882c518828c2),(357,p 0x6db5ca4a0524e44831439882c518828c2),(358,p 0x1b5494a418c6),(357,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step39471 : Forces 14 118 11 [1,8,0,0,6,10,4,7,0,0,0,3,2] [] Required := by
  refine priced 10002 [(1111,p 0x36daa5250252712930d2c418820c2),(556,p 0x36daa5250252712930d24318818c2)] ?_
  decide +kernel

theorem step39472 : Forces 14 118 11 [1,8,0,0,6,0,4,7,10,0,0,3,2] [] Required := by
  refine priced 10000 [(111,p 0x6db35491aa40d51c992629134518828c2),(778,p 0x6db354914a40a51c992628f2c518828c2),(222,p 0x6ca52878c628b1c318818c2),(222,p 0x1b294a0c630b1c318818c2),(556,p 0x18c6)] ?_
  decide +kernel

theorem step122958 : Forces 14 118 13 [1,8,0,0,6,0,4,7,0,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step122959 : Forces 14 118 13 [1,8,12,0,6,0,4,7,0,10,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a0524e44831458a41842082102)] ?_
  decide +kernel

theorem step122960 : Forces 14 118 13 [1,8,0,12,6,0,4,7,0,10,0,3,2] [] Required := by
  refine priced 10003 [(263,p 0x366ad46cd4a0624e54931441883c518828c2),(790,p 0x366ad45ca4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step122961 : Forces 14 118 13 [1,8,0,0,6,12,4,7,0,10,0,3,2] [] Required := by
  refine priced 9998 [(196,p 0x366ad46cd4a06a4e312614929344718838c2),(131,p 0xd9ab515292814938d24418820c2),(849,p 0xd9ab515292812938d24418820c2),(131,p 0xd9ab515292812938b24318818c2)] ?_
  decide +kernel

theorem step122962 : Forces 14 118 13 [1,8,0,0,6,0,4,7,12,10,0,3,2] [] Required := by
  refine priced 15 [(1,p 0x366ad435691ab40d59ca9462913c518828c2)] ?_
  decide +kernel

theorem step122963 : Forces 14 118 13 [1,8,0,0,6,0,4,7,0,10,12,3,2] [] Required := by
  refine priced 9998 [(385,p 0xd96940a49c890628f2c518828c2),(384,p 0xc94940a49c890628f2c518828c2),(769,p 0xa92940949c88e628b24318818c2)] ?_
  decide +kernel

theorem step75378 : Forces 14 118 12 [1,8,0,0,6,0,4,7,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step122958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122959⟩, step122960⟩, True.intro⟩, step122961⟩, True.intro⟩, True.intro⟩, step122962⟩, True.intro⟩, step122963⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39473 : Forces 14 118 11 [1,8,0,0,6,0,4,7,0,10,0,3,2] [] Required := by
  refine advance 6 8 ?_ step75378
  decide +kernel

theorem step39474 : Forces 14 118 11 [1,8,0,0,6,0,4,7,0,0,10,3,2] [] Required := by
  refine priced 1 [(1,p 0x2a4a5218c61218c6)] ?_
  decide +kernel

theorem step21199 : Forces 14 118 10 [1,8,0,0,6,0,4,7,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step39468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39469⟩, step39470⟩, True.intro⟩, step39471⟩, True.intro⟩, True.intro⟩, step39472⟩, step39473⟩, step39474⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11288 : Forces 14 118 9 [1,8,0,0,6,0,4,7,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step21199
  decide +kernel

theorem step21200 : Forces 14 118 10 [1,0,8,0,6,0,4,7,0,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f1883162882),(2,p 0xdb6a94940949c88e628d1083122082),(2,p 0x1b55325281e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step122964 : Forces 14 118 13 [1,9,8,0,6,0,4,7,0,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step122965 : Forces 14 118 13 [1,9,8,12,6,0,4,7,0,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step122966 : Forces 14 118 13 [1,9,8,0,6,12,4,7,0,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step155637 : Forces 14 118 14 [1,9,8,0,6,0,4,7,12,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step155638 : Forces 14 118 14 [1,9,8,13,6,0,4,7,12,0,0,3,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step155639 : Forces 14 118 14 [1,9,8,0,6,13,4,7,12,0,0,3,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step155640 : Forces 14 118 14 [1,9,8,0,6,0,4,7,12,13,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x366ad444831458a41842082102)] ?_
  decide +kernel

theorem step155641 : Forces 14 118 14 [1,9,8,0,6,0,4,7,12,0,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step122967 : Forces 14 118 13 [1,9,8,0,6,0,4,7,12,0,0,3,2] [] Required := by
  refine splitGap ?_ step155637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155638⟩, True.intro⟩, step155639⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155640⟩, step155641⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122968 : Forces 14 118 13 [1,9,8,0,6,0,4,7,0,12,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a0524e44831458a41842082102)] ?_
  decide +kernel

theorem step122969 : Forces 14 118 13 [1,9,8,0,6,0,4,7,0,0,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step75379 : Forces 14 118 12 [1,9,8,0,6,0,4,7,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step122964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122965⟩, True.intro⟩, step122966⟩, True.intro⟩, True.intro⟩, step122967⟩, step122968⟩, step122969⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39475 : Forces 14 118 11 [1,9,8,0,6,0,4,7,0,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step75379
  decide +kernel

theorem step21201 : Forces 14 118 10 [1,9,8,0,6,0,4,7,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step39475
  decide +kernel

theorem step21202 : Forces 14 118 10 [1,0,8,9,6,0,4,7,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398818c3162882),(2,p 0x36daa5250252722398a18c4122082),(2,p 0xdaa992940f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step21203 : Forces 14 118 10 [1,0,8,0,6,9,4,7,0,0,0,3,2] [] Required := by
  refine priced 10005 [(52,p 0x6db6cd4a05a4e292614929120831e3882),(62,p 0x6db6cc4a0524e292614929120831e3882),(52,p 0x6db6cc4a0524e292614929120831a3082),(952,p 0x1b6d5292812938d14830e1882),(787,p 0xdaaa92940b10830e1882),(290,p 0x1525290e1882)] ?_
  decide +kernel

theorem step21204 : Forces 14 118 10 [1,0,8,0,6,0,4,7,9,0,0,3,2] [] Required := by
  refine priced 9999 [(357,p 0x6db35491aa40a51c992628f1883162882),(357,p 0x6db354916a40a51c992628f1883162882),(715,p 0x1b54a52478c628b10830e1882)] ?_
  decide +kernel

theorem step21205 : Forces 14 118 10 [1,0,8,0,6,0,4,7,0,9,0,3,2] [] Required := by
  refine priced 10000 [(513,p 0x6cd5a8d96940a49c990628f1883162882),(256,p 0x6cd5a8b94940a49c890628d1483162882),(513,p 0x6cd5a8a94940949c890628b14830e1882)] ?_
  decide +kernel

theorem step21206 : Forces 14 118 10 [1,0,8,0,6,0,4,7,0,0,9,3,2] [] Required := by
  refine priced 10001 [(196,p 0x36d9a940a49c99262911c83162882),(49,p 0x36d96940a49c990628f1883162882),(49,p 0x36a94940949c890628d1483162882),(1324,p 0x36a92940949c88e628b14830e1882),(1176,p 0x4a5210840a1082)] ?_
  decide +kernel

theorem step11289 : Forces 14 118 9 [1,0,8,0,6,0,4,7,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step21200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step21201⟩, True.intro⟩, step21202⟩, True.intro⟩, step21203⟩, True.intro⟩, True.intro⟩, step21204⟩, step21205⟩, step21206⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11290 : Forces 14 118 9 [1,0,0,8,6,0,4,7,0,0,0,3,2] [] Required := by
  refine priced 9999 [(64,p 0xdb6d98940a49c992628931089a3082),(700,p 0xdb6d96940a49c99062873106962882),(191,p 0xdb6a94940949c89062873105962882),(383,p 0x36a92948631838a1082)] ?_
  decide +kernel

theorem step11291 : Forces 14 118 9 [1,0,0,0,6,8,4,7,0,0,0,3,2] [] Required := by
  refine priced 10001 [(714,p 0x6db6ca4a0524e25261e5962882),(357,p 0x36caa4a502527164922082),(358,p 0x36caa4a5025271648e1882),(357,p 0xa1082)] ?_
  decide +kernel

theorem step11292 : Forces 14 118 9 [1,0,0,0,6,0,4,7,8,0,0,3,2] [] Required := by
  refine priced 10001 [(71,p 0xdb66a92354816a39324c51e6962882),(709,p 0xdb66a922d4814a39324c51e6962882),(71,p 0xdb66a922d4814a39324c51e5962882),(142,p 0xd94a50f18c51638e1882),(142,p 0x36529418c61638e1882),(142,p 0x36529418c61238e1882),(283,p 0x38a1082)] ?_
  decide +kernel

theorem step11293 : Forces 14 118 9 [1,0,0,0,6,0,4,7,0,8,0,3,2] [] Required := by
  refine priced 7 [(1,p 0xd9ab517292814939120c51a5922082)] ?_
  decide +kernel

theorem step11294 : Forces 14 118 9 [1,0,0,0,6,0,4,7,0,0,8,3,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step4788 : Forces 14 118 8 [1,0,0,0,6,0,4,7,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step11287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11288⟩, step11289⟩, step11290⟩, True.intro⟩, step11291⟩, True.intro⟩, True.intro⟩, step11292⟩, step11293⟩, step11294⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
