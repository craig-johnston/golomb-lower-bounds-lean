import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step27577 : Forces 14 118 11 [1,3,9,0,5,0,0,0,7,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d54c831478c41852082902),(2,p 0xdb6529255344731468841842082102),(2,p 0x3652944d13c63142108)] ?_
  decide +kernel

theorem step27578 : Forces 14 118 11 [1,3,9,10,5,0,0,0,7,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa99062873103186),(2,p 0xdb652925534473143188),(2,p 0x1b294a2689e318a)] ?_
  decide +kernel

theorem step27579 : Forces 14 118 11 [1,3,9,0,5,10,0,0,7,0,0,6,2] [] Required := by
  refine priced 9998 [(769,p 0x6db35492ea92730939478c41862083102),(769,p 0x19294a2239ce),(770,p 0x17294a2239ce)] ?_
  decide +kernel

theorem step50992 : Forces 14 118 12 [1,3,9,0,5,0,10,0,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step50993 : Forces 14 118 12 [1,3,9,11,5,0,10,0,7,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step50994 : Forces 14 118 12 [1,3,9,0,5,11,10,0,7,0,0,6,2] [] Required := by
  refine priced 10004 [(667,p 0x36d9aa495290712830941478e41862083102),(666,p 0xc94a5084202108),(2667,p 0x5ca5284210)] ?_
  decide +kernel

theorem step161344 : Forces 14 118 15 [1,3,9,0,5,0,10,11,7,0,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step161345 : Forces 14 118 15 [1,3,9,14,5,0,10,11,7,0,0,6,2] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step173983 : Forces 14 118 16 [1,3,9,0,5,14,10,11,7,0,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c78c41852082902),(2,p 0x36d94a48a52068841842082102),(2,p 0x6ca5282108)] ?_
  decide +kernel

theorem step173984 : Forces 14 118 16 [1,3,9,15,5,14,10,11,7,0,0,6,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step180949 : Forces 14 118 17 [1,3,9,0,5,14,10,11,7,15,0,6,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step180950 : Forces 14 118 17 [1,3,9,16,5,14,10,11,7,15,0,6,2] [] Required := by
  refine collision 1 5 7 10 33 ?_
  decide +kernel

theorem step180951 : Forces 14 118 17 [1,3,9,0,5,14,10,11,7,15,16,6,2] [] Required := by
  refine collision 5 7 10 13 24 ?_
  decide +kernel

theorem step173985 : Forces 14 118 16 [1,3,9,0,5,14,10,11,7,15,0,6,2] [] Required := by
  refine splitGap ?_ step180949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180950⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180951⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173986 : Forces 14 118 16 [1,3,9,0,5,14,10,11,7,0,15,6,2] [] Required := by
  refine collision 6 8 10 12 21 ?_
  decide +kernel

theorem step161346 : Forces 14 118 15 [1,3,9,0,5,14,10,11,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step173983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173984⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173985⟩, step173986⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161347 : Forces 14 118 15 [1,3,9,0,5,0,10,11,7,14,0,6,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step173987 : Forces 14 118 16 [1,3,9,0,5,0,10,11,7,0,14,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c831478c41852082902),(2,p 0x6ca524529044731468841842082102),(2,p 0x52943c63142108)] ?_
  decide +kernel

theorem step173988 : Forces 14 118 16 [1,3,9,15,5,0,10,11,7,0,14,6,2] [] Required := by
  refine collision 3 5 10 12 20 ?_
  decide +kernel

theorem step173989 : Forces 14 118 16 [1,3,9,0,5,15,10,11,7,0,14,6,2] [] Required := by
  refine collision 4 6 10 12 20 ?_
  decide +kernel

theorem step173990 : Forces 14 118 16 [1,3,9,0,5,0,10,11,7,15,14,6,2] [] Required := by
  refine collision 8 10 10 13 22 ?_
  decide +kernel

theorem step161348 : Forces 14 118 15 [1,3,9,0,5,0,10,11,7,0,14,6,2] [] Required := by
  refine splitGap ?_ step173987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173988⟩, True.intro⟩, step173989⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173990⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134293 : Forces 14 118 14 [1,3,9,0,5,0,10,11,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step161344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step161345⟩, True.intro⟩, step161346⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161347⟩, step161348⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89699 : Forces 14 118 13 [1,3,9,0,5,0,10,11,7,0,0,6,2] [] Required := by
  refine advance 0 3 ?_ step134293
  decide +kernel

theorem step50995 : Forces 14 118 12 [1,3,9,0,5,0,10,11,7,0,0,6,2] [] Required := by
  refine advance 1 3 ?_ step89699
  decide +kernel

theorem step161349 : Forces 14 118 15 [1,3,9,0,5,0,10,0,7,11,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step161350 : Forces 14 118 15 [1,3,9,14,5,0,10,0,7,11,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c99062873103186),(2,p 0x1b356a2a4a0e4473143188),(2,p 0x1ab59321071e318a)] ?_
  decide +kernel

theorem step173991 : Forces 14 118 16 [1,3,9,0,5,14,10,0,7,11,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step173992 : Forces 14 118 16 [1,3,9,15,5,14,10,0,7,11,0,6,2] [] Required := by
  refine collision 2 4 5 7 24 ?_
  decide +kernel

theorem step180952 : Forces 14 118 17 [1,3,9,0,5,14,10,15,7,11,0,6,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step180953 : Forces 14 118 17 [1,3,9,16,5,14,10,15,7,11,0,6,2] [] Required := by
  refine collision 1 5 7 10 33 ?_
  decide +kernel

theorem step180954 : Forces 14 118 17 [1,3,9,0,5,14,10,15,7,11,16,6,2] [] Required := by
  refine collision 5 7 10 13 24 ?_
  decide +kernel

theorem step173993 : Forces 14 118 16 [1,3,9,0,5,14,10,15,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step180952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180953⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180954⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173994 : Forces 14 118 16 [1,3,9,0,5,14,10,0,7,11,15,6,2] [] Required := by
  refine priced 9 [(1,p 0xa92838841868a41852082902)] ?_
  decide +kernel

theorem step161351 : Forces 14 118 15 [1,3,9,0,5,14,10,0,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step173991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173992⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173993⟩, True.intro⟩, True.intro⟩, step173994⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161352 : Forces 14 118 15 [1,3,9,0,5,0,10,14,7,11,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad244731468a41852082902)] ?_
  decide +kernel

theorem step161353 : Forces 14 118 15 [1,3,9,0,5,0,10,0,7,11,14,6,2] [] Required := by
  refine priced 9 [(1,p 0x2a4a0e44731468a41852082902),(3,p 0x8420318c)] ?_
  decide +kernel

theorem step134294 : Forces 14 118 14 [1,3,9,0,5,0,10,0,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step161349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step161350⟩, True.intro⟩, step161351⟩, True.intro⟩, step161352⟩, True.intro⟩, True.intro⟩, step161353⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89700 : Forces 14 118 13 [1,3,9,0,5,0,10,0,7,11,0,6,2] [] Required := by
  refine advance 0 3 ?_ step134294
  decide +kernel

theorem step50996 : Forces 14 118 12 [1,3,9,0,5,0,10,0,7,11,0,6,2] [] Required := by
  refine advance 1 3 ?_ step89700
  decide +kernel

theorem step161354 : Forces 14 118 15 [1,3,9,0,5,0,10,0,7,0,11,6,2] [14] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step161355 : Forces 14 118 15 [1,3,9,14,5,0,10,0,7,0,11,6,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step161356 : Forces 14 118 15 [1,3,9,0,5,14,10,0,7,0,11,6,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step173995 : Forces 14 118 16 [1,3,9,0,5,0,10,14,7,0,11,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c831478c41852082902),(2,p 0x6ca524529044731468841842082102),(2,p 0x52943c63142108)] ?_
  decide +kernel

theorem step173996 : Forces 14 118 16 [1,3,9,15,5,0,10,14,7,0,11,6,2] [] Required := by
  refine collision 2 4 6 8 24 ?_
  decide +kernel

theorem step180955 : Forces 14 118 17 [1,3,9,0,5,15,10,14,7,0,11,6,2] [16] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c78c41852082902),(2,p 0xd94a48a52068841842082102),(2,p 0xa5282108)] ?_
  decide +kernel

theorem step180956 : Forces 14 118 17 [1,3,9,16,5,15,10,14,7,0,11,6,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step186439 : Forces 14 118 19 [1,3,9,0,5,15,10,14,7,16,11,6,2] [18] Required := by
  refine priced 58 [(4,p 0x78c41852082902),(2,p 0x68841842082102),(2,p 0x2108)] ?_
  decide +kernel

theorem step186440 : Forces 14 118 19 [1,3,9,18,5,15,10,14,7,16,11,6,2] [] Required := by
  refine collision 1 5 9 13 35 ?_
  decide +kernel

theorem step184988 : Forces 14 118 18 [1,3,9,0,5,15,10,14,7,16,11,6,2] [] Required := by
  refine splitGap ?_ step186439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186440⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180957 : Forces 14 118 17 [1,3,9,0,5,15,10,14,7,16,11,6,2] [] Required := by
  refine advance 10 12 ?_ step184988
  decide +kernel

theorem step173997 : Forces 14 118 16 [1,3,9,0,5,15,10,14,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step180955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180956⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180957⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step173998 : Forces 14 118 16 [1,3,9,0,5,0,10,14,7,15,11,6,2] [] Required := by
  refine priced 9 [(1,p 0x44831468a41852082902)] ?_
  decide +kernel

theorem step161357 : Forces 14 118 15 [1,3,9,0,5,0,10,14,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step173995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step173996⟩, True.intro⟩, step173997⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173998⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161358 : Forces 14 118 15 [1,3,9,0,5,0,10,0,7,14,11,6,2] [] Required := by
  refine priced 9 [(1,p 0x2a4a0e44731468a41852082902),(3,p 0x8420318c)] ?_
  decide +kernel

theorem step134295 : Forces 14 118 14 [1,3,9,0,5,0,10,0,7,0,11,6,2] [] Required := by
  refine splitGap ?_ step161354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step161355⟩, True.intro⟩, step161356⟩, True.intro⟩, step161357⟩, True.intro⟩, step161358⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89701 : Forces 14 118 13 [1,3,9,0,5,0,10,0,7,0,11,6,2] [] Required := by
  refine advance 0 3 ?_ step134295
  decide +kernel

theorem step50997 : Forces 14 118 12 [1,3,9,0,5,0,10,0,7,0,11,6,2] [] Required := by
  refine advance 1 3 ?_ step89701
  decide +kernel

theorem step27580 : Forces 14 118 11 [1,3,9,0,5,0,10,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step50992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step50993⟩, True.intro⟩, step50994⟩, True.intro⟩, step50995⟩, True.intro⟩, step50996⟩, step50997⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step50998 : Forces 14 118 12 [1,3,9,0,5,0,0,10,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c831478c41852082902),(2,p 0x6db294914a41344731468841842082102),(2,p 0xd94a5113c63142108)] ?_
  decide +kernel

theorem step50999 : Forces 14 118 12 [1,3,9,11,5,0,0,10,7,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a99062873103186),(2,p 0x6db294914a4134473143188),(2,p 0x6ca52889e318a)] ?_
  decide +kernel

theorem step51000 : Forces 14 118 12 [1,3,9,0,5,11,0,10,7,0,0,6,2] [] Required := by
  refine priced 9998 [(769,p 0x36d9aa48b520992730939478c41862083102),(2308,p 0x5ca52839ce)] ?_
  decide +kernel

theorem step161359 : Forces 14 118 15 [1,3,9,0,5,0,11,10,7,0,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step161360 : Forces 14 118 15 [1,3,9,14,5,0,11,10,7,0,0,6,2] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step173999 : Forces 14 118 16 [1,3,9,0,5,14,11,10,7,0,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c78c41852082902),(2,p 0x36d94a48a52068841842082102),(2,p 0x6ca5282108)] ?_
  decide +kernel

theorem step174000 : Forces 14 118 16 [1,3,9,15,5,14,11,10,7,0,0,6,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step180958 : Forces 14 118 17 [1,3,9,0,5,14,11,10,7,15,0,6,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step180959 : Forces 14 118 17 [1,3,9,16,5,14,11,10,7,15,0,6,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step180960 : Forces 14 118 17 [1,3,9,0,5,14,11,10,7,15,16,6,2] [] Required := by
  refine collision 8 10 10 12 22 ?_
  decide +kernel

theorem step174001 : Forces 14 118 16 [1,3,9,0,5,14,11,10,7,15,0,6,2] [] Required := by
  refine splitGap ?_ step180958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step180959⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180960⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step174002 : Forces 14 118 16 [1,3,9,0,5,14,11,10,7,0,15,6,2] [] Required := by
  refine collision 6 8 10 12 21 ?_
  decide +kernel

theorem step161361 : Forces 14 118 15 [1,3,9,0,5,14,11,10,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step173999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174000⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174001⟩, step174002⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step161362 : Forces 14 118 15 [1,3,9,0,5,0,11,10,7,14,0,6,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step174003 : Forces 14 118 16 [1,3,9,0,5,0,11,10,7,0,14,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c831478c41852082902),(2,p 0x6ca524529044731468841842082102),(2,p 0x52943c63142108)] ?_
  decide +kernel

theorem step174004 : Forces 14 118 16 [1,3,9,15,5,0,11,10,7,0,14,6,2] [] Required := by
  refine collision 3 5 10 12 20 ?_
  decide +kernel

theorem step174005 : Forces 14 118 16 [1,3,9,0,5,15,11,10,7,0,14,6,2] [] Required := by
  refine collision 4 6 10 12 20 ?_
  decide +kernel

theorem step174006 : Forces 14 118 16 [1,3,9,0,5,0,11,10,7,15,14,6,2] [] Required := by
  refine collision 8 10 10 13 22 ?_
  decide +kernel

theorem step161363 : Forces 14 118 15 [1,3,9,0,5,0,11,10,7,0,14,6,2] [] Required := by
  refine splitGap ?_ step174003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step174004⟩, True.intro⟩, step174005⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174006⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134296 : Forces 14 118 14 [1,3,9,0,5,0,11,10,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step161359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step161360⟩, True.intro⟩, step161361⟩, True.intro⟩, True.intro⟩, True.intro⟩, step161362⟩, step161363⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89702 : Forces 14 118 13 [1,3,9,0,5,0,11,10,7,0,0,6,2] [] Required := by
  refine advance 0 3 ?_ step134296
  decide +kernel

theorem step51001 : Forces 14 118 12 [1,3,9,0,5,0,11,10,7,0,0,6,2] [] Required := by
  refine advance 1 3 ?_ step89702
  decide +kernel

theorem step51002 : Forces 14 118 12 [1,3,9,0,5,0,0,10,7,11,0,6,2] [] Required := by
  refine priced 4999 [(345,p 0x366ad4356916b41544831468a41852082902),(172,p 0x1b356a16b49344731468a41852082902),(345,p 0x16b58f3463142108),(862,p 0x1e318c)] ?_
  decide +kernel

theorem step51003 : Forces 14 118 12 [1,3,9,0,5,0,0,10,7,0,11,6,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step27581 : Forces 14 118 11 [1,3,9,0,5,0,0,10,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step50998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step50999⟩, True.intro⟩, step51000⟩, step51001⟩, True.intro⟩, True.intro⟩, step51002⟩, step51003⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27582 : Forces 14 118 11 [1,3,9,0,5,0,0,0,7,10,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad255344731468a41852082902),(3,p 0x89e318c)] ?_
  decide +kernel

theorem step27583 : Forces 14 118 11 [1,3,9,0,5,0,0,0,7,0,10,6,2] [] Required := by
  refine priced 10003 [(667,p 0x366a9255344731468a41852082902),(2000,p 0x52944cf3463142108),(2000,p 0x14a5113c63182108)] ?_
  decide +kernel

theorem step14448 : Forces 14 118 10 [1,3,9,0,5,0,0,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step27577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step27578⟩, True.intro⟩, step27579⟩, step27580⟩, step27581⟩, True.intro⟩, step27582⟩, step27583⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27584 : Forces 14 118 11 [1,3,0,9,5,0,0,0,7,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d54c8314398834518828c2),(2,p 0xdb65292553447314318824418820c2),(2,p 0x1b294a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step27585 : Forces 14 118 11 [1,3,10,9,5,0,0,0,7,0,0,6,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step27586 : Forces 14 118 11 [1,3,0,9,5,10,0,0,7,0,0,6,2] [] Required := by
  refine priced 10006 [(313,p 0x6db35492ea92730939441c834618830c2),(312,p 0x6db35492ea92730839439c834518828c2),(313,p 0x6db35492e992730839439c834518828c2),(312,p 0xb5ac4210)] ?_
  decide +kernel

theorem step27587 : Forces 14 118 11 [1,3,0,9,5,0,10,0,7,0,0,6,2] [] Required := by
  refine priced 10001 [(167,p 0x6db35492e520e4c9314418834618830c2),(500,p 0x6db35492e520e4c8314398834518828c2),(166,p 0x6db35492a4a0e4c831439882c518828c2),(167,p 0x6db2d492a4a0e44731439882c518828c2),(667,p 0xb5ac4210)] ?_
  decide +kernel

theorem step51004 : Forces 14 118 12 [1,3,0,9,5,0,0,10,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c8314398834518828c2),(2,p 0x6db294914a413447314318824418820c2),(2,p 0x6ca52889e318a1c318818c2)] ?_
  decide +kernel

theorem step51005 : Forces 14 118 12 [1,3,11,9,5,0,0,10,7,0,0,6,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step51006 : Forces 14 118 12 [1,3,0,9,5,11,0,10,7,0,0,6,2] [] Required := by
  refine priced 9997 [(417,p 0x36d9aa48d520a92730939441c834618830c2),(416,p 0x36d9aa48b520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step51007 : Forces 14 118 12 [1,3,0,9,5,0,11,10,7,0,0,6,2] [] Required := by
  refine priced 5001 [(121,p 0x36d9aa48b520528e4c9314418834618830c2),(282,p 0x36d9aa48b520528e4c8314398834518828c2),(81,p 0x1b6cb524529044731431882c518828c2)] ?_
  decide +kernel

theorem step51008 : Forces 14 118 12 [1,3,0,9,5,0,0,10,7,11,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c8314398834518828c2)] ?_
  decide +kernel

theorem step51009 : Forces 14 118 12 [1,3,0,9,5,0,0,10,7,0,11,6,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step27588 : Forces 14 118 11 [1,3,0,9,5,0,0,10,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step51004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51005⟩, True.intro⟩, True.intro⟩, step51006⟩, step51007⟩, True.intro⟩, True.intro⟩, step51008⟩, step51009⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27589 : Forces 14 118 11 [1,3,0,9,5,0,0,0,7,10,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x6cd5a86ad25d54c8314398834518828c2)] ?_
  decide +kernel

theorem step51010 : Forces 14 118 12 [1,3,0,9,5,0,0,0,7,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d54c8314398834518828c2),(2,p 0x365292553447314318824418820c2),(2,p 0x294a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step51011 : Forces 14 118 12 [1,3,11,9,5,0,0,0,7,0,10,6,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step51012 : Forces 14 118 12 [1,3,0,9,5,11,0,0,7,0,10,6,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step51013 : Forces 14 118 12 [1,3,0,9,5,0,11,0,7,0,10,6,2] [] Required := by
  refine priced 9 [(1,p 0x1b35492a4a0e4c831439882c518828c2)] ?_
  decide +kernel

theorem step51014 : Forces 14 118 12 [1,3,0,9,5,0,0,11,7,0,10,6,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step51015 : Forces 14 118 12 [1,3,0,9,5,0,0,0,7,11,10,6,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step27590 : Forces 14 118 11 [1,3,0,9,5,0,0,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step51010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51011⟩, True.intro⟩, True.intro⟩, step51012⟩, step51013⟩, step51014⟩, True.intro⟩, step51015⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14449 : Forces 14 118 10 [1,3,0,9,5,0,0,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step27584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27585⟩, True.intro⟩, True.intro⟩, step27586⟩, step27587⟩, step27588⟩, True.intro⟩, step27589⟩, step27590⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step27591 : Forces 14 118 11 [1,3,0,0,5,9,0,0,7,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d524e610728f34518828c2),(2,p 0xdb6529255320e60e728d24418820c2),(2,p 0x1b294a2688e73091c318818c2)] ?_
  decide +kernel

theorem step27592 : Forces 14 118 11 [1,3,10,0,5,9,0,0,7,0,0,6,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step27593 : Forces 14 118 11 [1,3,0,10,5,9,0,0,7,0,0,6,2] [] Required := by
  refine priced 10006 [(313,p 0x6db35492ea92730939441c834618830c2),(312,p 0x6db35492ea92730839439c834518828c2),(313,p 0x6db35492e992730839439c834518828c2),(312,p 0xb5ac4210)] ?_
  decide +kernel

theorem step51016 : Forces 14 118 12 [1,3,0,0,5,9,10,0,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step51017 : Forces 14 118 12 [1,3,11,0,5,9,10,0,7,0,0,6,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step51018 : Forces 14 118 12 [1,3,0,11,5,9,10,0,7,0,0,6,2] [] Required := by
  refine priced 10000 [(455,p 0x36d9aa4972907128309414420834618830c2),(454,p 0x1b6cd524b948389418420a34518828c2)] ?_
  decide +kernel

theorem step51019 : Forces 14 118 12 [1,3,0,0,5,9,10,11,7,0,0,6,2] [] Required := by
  refine priced 13 [(1,p 0xdb66a922d4814a38f34518828c2),(1,p 0x36a94a48b1c318818c2)] ?_
  decide +kernel

theorem step89703 : Forces 14 118 13 [1,3,0,0,5,9,10,0,7,11,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step134297 : Forces 14 118 14 [1,3,12,0,5,9,10,0,7,11,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step134298 : Forces 14 118 14 [1,3,12,13,5,9,10,0,7,11,0,6,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step134299 : Forces 14 118 14 [1,3,12,0,5,9,10,13,7,11,0,6,2] [] Required := by
  refine priced 9998 [(769,p 0x1b356a1ab48c5a078c41862083102),(1539,p 0x5ad6)] ?_
  decide +kernel

theorem step134300 : Forces 14 118 14 [1,3,12,0,5,9,10,0,7,11,13,6,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step89704 : Forces 14 118 13 [1,3,12,0,5,9,10,0,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step134297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step134298⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134299⟩, True.intro⟩, True.intro⟩, step134300⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89705 : Forces 14 118 13 [1,3,0,12,5,9,10,0,7,11,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step89706 : Forces 14 118 13 [1,3,0,0,5,9,10,12,7,11,0,6,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step89707 : Forces 14 118 13 [1,3,0,0,5,9,10,0,7,11,12,6,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step51020 : Forces 14 118 12 [1,3,0,0,5,9,10,0,7,11,0,6,2] [] Required := by
  refine splitGap ?_ step89703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89704⟩, step89705⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89706⟩, True.intro⟩, True.intro⟩, step89707⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51021 : Forces 14 118 12 [1,3,0,0,5,9,10,0,7,0,11,6,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step27594 : Forces 14 118 11 [1,3,0,0,5,9,10,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step51016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51017⟩, step51018⟩, True.intro⟩, True.intro⟩, True.intro⟩, step51019⟩, True.intro⟩, step51020⟩, step51021⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51022 : Forces 14 118 12 [1,3,0,0,5,9,0,10,7,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e610728f34518828c2),(2,p 0x6db294914a41320e60e728d24418820c2),(2,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step51023 : Forces 14 118 12 [1,3,11,0,5,9,0,10,7,0,0,6,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step51024 : Forces 14 118 12 [1,3,0,11,5,9,0,10,7,0,0,6,2] [] Required := by
  refine priced 9997 [(417,p 0x36d9aa48d520a92730939441c834618830c2),(416,p 0x36d9aa48b520a92730939441c834618830c2)] ?_
  decide +kernel

theorem step89708 : Forces 14 118 13 [1,3,0,0,5,9,11,10,7,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step89709 : Forces 14 118 13 [1,3,12,0,5,9,11,10,7,0,0,6,2] [] Required := by
  refine priced 10003 [(667,p 0x6db354916a40a51c78c41862083102),(666,p 0x1b54a5242908),(1334,p 0x2e5294)] ?_
  decide +kernel

theorem step89710 : Forces 14 118 13 [1,3,0,12,5,9,11,10,7,0,0,6,2] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step89711 : Forces 14 118 13 [1,3,0,0,5,9,11,10,7,12,0,6,2] [] Required := by
  refine priced 9996 [(694,p 0x6cd5a86ad2356816b39134618830c2),(139,p 0xd96b50b1c318818c2),(417,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step89712 : Forces 14 118 13 [1,3,0,0,5,9,11,10,7,0,12,6,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step51025 : Forces 14 118 12 [1,3,0,0,5,9,11,10,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step89708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89709⟩, step89710⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89711⟩, step89712⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51026 : Forces 14 118 12 [1,3,0,0,5,9,0,10,7,11,0,6,2] [] Required := by
  refine priced 10003 [(725,p 0x366ad435691ab41528e612728f34618830c2),(289,p 0xd96b5111ce60e728b1c318818c2),(145,p 0xb5ac39ce1c318818c2)] ?_
  decide +kernel

theorem step51027 : Forces 14 118 12 [1,3,0,0,5,9,0,10,7,0,11,6,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step27595 : Forces 14 118 11 [1,3,0,0,5,9,0,10,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step51022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51023⟩, step51024⟩, True.intro⟩, True.intro⟩, step51025⟩, True.intro⟩, True.intro⟩, step51026⟩, step51027⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51028 : Forces 14 118 12 [1,3,0,0,5,9,0,0,7,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e610728f34518828c2),(2,p 0x366ad455320e60e728d24418820c2),(2,p 0x356b2688e73091c318818c2)] ?_
  decide +kernel

theorem step51029 : Forces 14 118 12 [1,3,11,0,5,9,0,0,7,10,0,6,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step51030 : Forces 14 118 12 [1,3,0,11,5,9,0,0,7,10,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step89713 : Forces 14 118 13 [1,3,0,0,5,9,11,0,7,10,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step134301 : Forces 14 118 14 [1,3,12,0,5,9,11,0,7,10,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step134302 : Forces 14 118 14 [1,3,12,13,5,9,11,0,7,10,0,6,2] [] Required := by
  refine collision 2 4 4 7 25 ?_
  decide +kernel

theorem step134303 : Forces 14 118 14 [1,3,12,0,5,9,11,13,7,10,0,6,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step134304 : Forces 14 118 14 [1,3,12,0,5,9,11,0,7,10,13,6,2] [] Required := by
  refine priced 2 [(1,p 0x94202908)] ?_
  decide +kernel

theorem step89714 : Forces 14 118 13 [1,3,12,0,5,9,11,0,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step134301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step134302⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134303⟩, True.intro⟩, True.intro⟩, step134304⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step89715 : Forces 14 118 13 [1,3,0,12,5,9,11,0,7,10,0,6,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step89716 : Forces 14 118 13 [1,3,0,0,5,9,11,12,7,10,0,6,2] [] Required := by
  refine priced 9996 [(694,p 0x6cd5a86ad2356816b39134618830c2),(139,p 0xd96b50b1c318818c2),(417,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step89717 : Forces 14 118 13 [1,3,0,0,5,9,11,0,7,10,12,6,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step51031 : Forces 14 118 12 [1,3,0,0,5,9,11,0,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step89713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89714⟩, step89715⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89716⟩, True.intro⟩, True.intro⟩, step89717⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51032 : Forces 14 118 12 [1,3,0,0,5,9,0,11,7,10,0,6,2] [] Required := by
  refine priced 10003 [(725,p 0x366ad435691ab41528e612728f34618830c2),(289,p 0xd96b5111ce60e728b1c318818c2),(145,p 0xb5ac39ce1c318818c2)] ?_
  decide +kernel

theorem step51033 : Forces 14 118 12 [1,3,0,0,5,9,0,0,7,10,11,6,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step27596 : Forces 14 118 11 [1,3,0,0,5,9,0,0,7,10,0,6,2] [] Required := by
  refine splitGap ?_ step51028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51029⟩, step51030⟩, True.intro⟩, True.intro⟩, step51031⟩, step51032⟩, True.intro⟩, True.intro⟩, step51033⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51034 : Forces 14 118 12 [1,3,0,0,5,9,0,0,7,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e610728f34518828c2),(2,p 0x36529255320e60e728d24418820c2),(2,p 0x294a2688e73091c318818c2)] ?_
  decide +kernel

theorem step51035 : Forces 14 118 12 [1,3,11,0,5,9,0,0,7,0,10,6,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step51036 : Forces 14 118 12 [1,3,0,11,5,9,0,0,7,0,10,6,2] [] Required := by
  refine collision 3 5 10 12 16 ?_
  decide +kernel

theorem step89718 : Forces 14 118 13 [1,3,0,0,5,9,11,0,7,0,10,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step89719 : Forces 14 118 13 [1,3,12,0,5,9,11,0,7,0,10,6,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step89720 : Forces 14 118 13 [1,3,0,12,5,9,11,0,7,0,10,6,2] [] Required := by
  refine priced 10000 [(455,p 0xd9aa4972907128309414420834618830c2),(454,p 0x6cd524b948389418420a34518828c2)] ?_
  decide +kernel

theorem step134305 : Forces 14 118 14 [1,3,0,0,5,9,11,12,7,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step134306 : Forces 14 118 14 [1,3,13,0,5,9,11,12,7,0,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step134307 : Forces 14 118 14 [1,3,0,13,5,9,11,12,7,0,10,6,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step134308 : Forces 14 118 14 [1,3,0,0,5,9,11,12,7,13,10,6,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step89721 : Forces 14 118 13 [1,3,0,0,5,9,11,12,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step134305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134306⟩, step134307⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134308⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134309 : Forces 14 118 14 [1,3,0,0,5,9,11,0,7,12,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x2e520e250610828f34518828c2),(2,p 0x15250710830d24418820c2),(2,p 0x99083891c318818c2)] ?_
  decide +kernel

theorem step134310 : Forces 14 118 14 [1,3,13,0,5,9,11,0,7,12,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step134311 : Forces 14 118 14 [1,3,0,13,5,9,11,0,7,12,10,6,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step134312 : Forces 14 118 14 [1,3,0,0,5,9,11,13,7,12,10,6,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step89722 : Forces 14 118 13 [1,3,0,0,5,9,11,0,7,12,10,6,2] [] Required := by
  refine splitGap ?_ step134309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134310⟩, step134311⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134312⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51037 : Forces 14 118 12 [1,3,0,0,5,9,11,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step89718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step89719⟩, step89720⟩, True.intro⟩, True.intro⟩, True.intro⟩, step89721⟩, True.intro⟩, step89722⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51038 : Forces 14 118 12 [1,3,0,0,5,9,0,11,7,0,10,6,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step51039 : Forces 14 118 12 [1,3,0,0,5,9,0,0,7,11,10,6,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step27597 : Forces 14 118 11 [1,3,0,0,5,9,0,0,7,0,10,6,2] [] Required := by
  refine splitGap ?_ step51034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step51035⟩, step51036⟩, True.intro⟩, True.intro⟩, step51037⟩, step51038⟩, True.intro⟩, step51039⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14450 : Forces 14 118 10 [1,3,0,0,5,9,0,0,7,0,0,6,2] [] Required := by
  refine splitGap ?_ step27591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step27592⟩, step27593⟩, True.intro⟩, True.intro⟩, step27594⟩, step27595⟩, True.intro⟩, step27596⟩, step27597⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
