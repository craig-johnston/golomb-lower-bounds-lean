import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step12530 : Forces 14 118 10 [1,5,0,0,2,0,0,8,0,0,0,4,3] [9] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a990628f34518828c2),(2,p 0x1b6d529282688e628d24418820c2),(2,p 0x1b55325282278c62891c318818c2)] ?_
  decide +kernel

theorem step23458 : Forces 14 118 11 [1,5,9,0,2,0,0,8,0,0,0,4,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6d9694154c831478c41852082902),(2,p 0xdb6a94941344731468841842082102),(2,p 0xdaa99294113c63142108)] ?_
  decide +kernel

theorem step23459 : Forces 14 118 11 [1,5,9,10,2,0,0,8,0,0,0,4,3] [] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a99062873103186),(2,p 0xdb6a9494134473143188),(2,p 0x6d54c94a089e318a)] ?_
  decide +kernel

theorem step23460 : Forces 14 118 11 [1,5,9,0,2,10,0,8,0,0,0,4,3] [] Required := by
  refine priced 80 [(1,p 0x6db6cb4a0a92730939478c41862083102),(2,p 0x6db6cb4a0a92730839478c41862083102),(1,p 0x6db5ca4a0a92730839478c41862083102),(1,p 0x6db5ca4a0990730839468c41852082902),(18,p 0x32a92948739c2108),(14,p 0x5494a439ce)] ?_
  decide +kernel

theorem step44072 : Forces 14 118 12 [1,5,9,0,2,0,10,8,0,0,0,4,3] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step44073 : Forces 14 118 12 [1,5,9,11,2,0,10,8,0,0,0,4,3] [] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c99062873103186),(2,p 0x6db54a4a04a4e4473143188),(2,p 0x1b55325281e318a)] ?_
  decide +kernel

theorem step44074 : Forces 14 118 12 [1,5,9,0,2,11,10,8,0,0,0,4,3] [] Required := by
  refine priced 10002 [(364,p 0x36db25250292712930949478c41862083102),(545,p 0xdb6a94940949c68a41852082902),(182,p 0x6d54c94a02908),(3273,p 0xbaa4a52)] ?_
  decide +kernel

theorem step83016 : Forces 14 118 13 [1,5,9,0,2,0,10,8,11,0,0,4,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step83017 : Forces 14 118 13 [1,5,9,12,2,0,10,8,11,0,0,4,3] [] Required := by
  refine collision 0 5 6 9 29 ?_
  decide +kernel

theorem step83018 : Forces 14 118 13 [1,5,9,0,2,12,10,8,11,0,0,4,3] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step130999 : Forces 14 118 14 [1,5,9,0,2,0,10,8,11,12,0,4,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step131000 : Forces 14 118 14 [1,5,9,13,2,0,10,8,11,12,0,4,3] [] Required := by
  refine collision 1 5 6 9 29 ?_
  decide +kernel

theorem step131001 : Forces 14 118 14 [1,5,9,0,2,13,10,8,11,12,0,4,3] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step131002 : Forces 14 118 14 [1,5,9,0,2,0,10,8,11,12,13,4,3] [] Required := by
  refine collision 6 9 9 12 29 ?_
  decide +kernel

theorem step83019 : Forces 14 118 13 [1,5,9,0,2,0,10,8,11,12,0,4,3] [] Required := by
  refine splitGap ?_ step130999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131000⟩, True.intro⟩, step131001⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131002⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83020 : Forces 14 118 13 [1,5,9,0,2,0,10,8,11,0,12,4,3] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step44075 : Forces 14 118 12 [1,5,9,0,2,0,10,8,11,0,0,4,3] [] Required := by
  refine splitGap ?_ step83016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step83017⟩, True.intro⟩, step83018⟩, True.intro⟩, True.intro⟩, True.intro⟩, step83019⟩, step83020⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83021 : Forces 14 118 13 [1,5,9,0,2,0,10,8,0,11,0,4,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step83022 : Forces 14 118 13 [1,5,9,12,2,0,10,8,0,11,0,4,3] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step83023 : Forces 14 118 13 [1,5,9,0,2,12,10,8,0,11,0,4,3] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step131003 : Forces 14 118 14 [1,5,9,0,2,0,10,8,12,11,0,4,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step131004 : Forces 14 118 14 [1,5,9,13,2,0,10,8,12,11,0,4,3] [] Required := by
  refine collision 0 5 6 9 30 ?_
  decide +kernel

theorem step131005 : Forces 14 118 14 [1,5,9,0,2,13,10,8,12,11,0,4,3] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step131006 : Forces 14 118 14 [1,5,9,0,2,0,10,8,12,11,13,4,3] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step83024 : Forces 14 118 13 [1,5,9,0,2,0,10,8,12,11,0,4,3] [] Required := by
  refine splitGap ?_ step131003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131004⟩, True.intro⟩, step131005⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131006⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83025 : Forces 14 118 13 [1,5,9,0,2,0,10,8,0,11,12,4,3] [] Required := by
  refine priced 11 [(1,p 0x64a4a04a4e44831468a41852082902),(1,p 0x2a4a503c73142908)] ?_
  decide +kernel

theorem step44076 : Forces 14 118 12 [1,5,9,0,2,0,10,8,0,11,0,4,3] [] Required := by
  refine splitGap ?_ step83021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step83022⟩, True.intro⟩, step83023⟩, True.intro⟩, True.intro⟩, step83024⟩, True.intro⟩, step83025⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44077 : Forces 14 118 12 [1,5,9,0,2,0,10,8,0,0,11,4,3] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step23461 : Forces 14 118 11 [1,5,9,0,2,0,10,8,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step44072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step44073⟩, True.intro⟩, step44074⟩, True.intro⟩, True.intro⟩, step44075⟩, step44076⟩, step44077⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23462 : Forces 14 118 11 [1,5,9,0,2,0,0,8,10,0,0,4,3] [] Required := by
  refine priced 13 [(1,p 0x6db354916a4154c931478c41852082902),(1,p 0x36a94a4913463142908)] ?_
  decide +kernel

theorem step44078 : Forces 14 118 12 [1,5,9,0,2,0,0,8,0,10,0,4,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step44079 : Forces 14 118 12 [1,5,9,11,2,0,0,8,0,10,0,4,3] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step44080 : Forces 14 118 12 [1,5,9,0,2,11,0,8,0,10,0,4,3] [] Required := by
  refine priced 10004 [(323,p 0x366ad46cc4a0a92730939478c41862083102),(645,p 0x366ad45ca4a0990730839468a41852082902),(1935,p 0x16b5894a439ce)] ?_
  decide +kernel

theorem step83026 : Forces 14 118 13 [1,5,9,0,2,0,11,8,0,10,0,4,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step83027 : Forces 14 118 13 [1,5,9,12,2,0,11,8,0,10,0,4,3] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step83028 : Forces 14 118 13 [1,5,9,0,2,12,11,8,0,10,0,4,3] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step131007 : Forces 14 118 14 [1,5,9,0,2,0,11,8,12,10,0,4,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step131008 : Forces 14 118 14 [1,5,9,13,2,0,11,8,12,10,0,4,3] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step131009 : Forces 14 118 14 [1,5,9,0,2,13,11,8,12,10,0,4,3] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step131010 : Forces 14 118 14 [1,5,9,0,2,0,11,8,12,10,13,4,3] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step83029 : Forces 14 118 13 [1,5,9,0,2,0,11,8,12,10,0,4,3] [] Required := by
  refine splitGap ?_ step131007 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131008⟩, True.intro⟩, step131009⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131010⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83030 : Forces 14 118 13 [1,5,9,0,2,0,11,8,0,10,12,4,3] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step44081 : Forces 14 118 12 [1,5,9,0,2,0,11,8,0,10,0,4,3] [] Required := by
  refine splitGap ?_ step83026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step83027⟩, True.intro⟩, step83028⟩, True.intro⟩, True.intro⟩, step83029⟩, True.intro⟩, step83030⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44082 : Forces 14 118 12 [1,5,9,0,2,0,0,8,11,10,0,4,3] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c931468c41852082902)] ?_
  decide +kernel

theorem step44083 : Forces 14 118 12 [1,5,9,0,2,0,0,8,0,10,11,4,3] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step23463 : Forces 14 118 11 [1,5,9,0,2,0,0,8,0,10,0,4,3] [] Required := by
  refine splitGap ?_ step44078 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step44079⟩, True.intro⟩, step44080⟩, step44081⟩, True.intro⟩, step44082⟩, True.intro⟩, step44083⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23464 : Forces 14 118 11 [1,5,9,0,2,0,0,8,0,0,10,4,3] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step12531 : Forces 14 118 10 [1,5,9,0,2,0,0,8,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step23458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step23459⟩, True.intro⟩, step23460⟩, step23461⟩, True.intro⟩, step23462⟩, step23463⟩, step23464⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12532 : Forces 14 118 10 [1,5,0,9,2,0,0,8,0,0,0,4,3] [] Required := by
  refine priced 9997 [(305,p 0xdb6d9694154c8314418834618828c2),(458,p 0xdb6d9694154c8314398834518828c2),(229,p 0xdb6b94941344731439882c518828c2),(153,p 0x6ad625291e318c),(305,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step12533 : Forces 14 118 10 [1,5,0,0,2,9,0,8,0,0,0,4,3] [] Required := by
  refine priced 10001 [(623,p 0xdb6d98941524e612729134618830c2),(31,p 0xdb6b94941320e610728d2c518828c2),(499,p 0xdb2a9294111ce60e728b1c318818c2),(218,p 0x195494a439ce1c318818c2),(93,p 0x14a50739c18c6)] ?_
  decide +kernel

theorem step23465 : Forces 14 118 11 [1,5,0,0,2,0,9,8,0,0,0,4,3] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f34518828c2),(2,p 0xdb6a94940949c88e628d24418820c2),(2,p 0x6d54c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step44084 : Forces 14 118 12 [1,5,10,0,2,0,9,8,0,0,0,4,3] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step44085 : Forces 14 118 12 [1,5,10,11,2,0,9,8,0,0,0,4,3] [] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c99062873103186),(2,p 0x6db54a4a04a4e4473143188),(2,p 0x1b55325281e318a)] ?_
  decide +kernel

theorem step44086 : Forces 14 118 12 [1,5,10,0,2,11,9,8,0,0,0,4,3] [] Required := by
  refine priced 10002 [(364,p 0x36db25250292712930949478c41862083102),(545,p 0xdb6a94940949c68a41852082902),(182,p 0x6d54c94a02908),(3273,p 0xbaa4a52)] ?_
  decide +kernel

theorem step83031 : Forces 14 118 13 [1,5,10,0,2,0,9,8,11,0,0,4,3] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step83032 : Forces 14 118 13 [1,5,10,12,2,0,9,8,11,0,0,4,3] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step83033 : Forces 14 118 13 [1,5,10,0,2,12,9,8,11,0,0,4,3] [] Required := by
  refine priced 10006 [(278,p 0x1b6cd5246a90294714a30a51488c41862083102),(278,p 0xdb66a92314814a38a51888c41862083102),(1111,p 0x1b54a5242908)] ?_
  decide +kernel

theorem step83034 : Forces 14 118 13 [1,5,10,0,2,0,9,8,11,12,0,4,3] [] Required := by
  refine priced 20 [(1,p 0xd9ab50d5a45ad04c931478c41852082902),(1,p 0xd9ab50d5a45ad04c931468a41852082902)] ?_
  decide +kernel

theorem step83035 : Forces 14 118 13 [1,5,10,0,2,0,9,8,11,0,12,4,3] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step44087 : Forces 14 118 12 [1,5,10,0,2,0,9,8,11,0,0,4,3] [] Required := by
  refine splitGap ?_ step83031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step83032⟩, True.intro⟩, step83033⟩, True.intro⟩, True.intro⟩, True.intro⟩, step83034⟩, step83035⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83036 : Forces 14 118 13 [1,5,10,0,2,0,9,8,0,11,0,4,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step83037 : Forces 14 118 13 [1,5,10,12,2,0,9,8,0,11,0,4,3] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c99062873103186),(2,p 0x366ad454a4a04a4e4473143188),(2,p 0x1ab59325281e318a)] ?_
  decide +kernel

theorem step83038 : Forces 14 118 13 [1,5,10,0,2,12,9,8,0,11,0,4,3] [] Required := by
  refine priced 10001 [(222,p 0x1b356a365250292712930949478c41852082902),(445,p 0x6cd5a8a94940949c68a41852082902),(1777,p 0x6ad65494a02908)] ?_
  decide +kernel

theorem step131011 : Forces 14 118 14 [1,5,10,0,2,0,9,8,12,11,0,4,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step131012 : Forces 14 118 14 [1,5,10,13,2,0,9,8,12,11,0,4,3] [] Required := by
  refine collision 2 4 8 10 23 ?_
  decide +kernel

theorem step131013 : Forces 14 118 14 [1,5,10,0,2,13,9,8,12,11,0,4,3] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step131014 : Forces 14 118 14 [1,5,10,0,2,0,9,8,12,11,13,4,3] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step83039 : Forces 14 118 13 [1,5,10,0,2,0,9,8,12,11,0,4,3] [] Required := by
  refine splitGap ?_ step131011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131012⟩, True.intro⟩, step131013⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131014⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83040 : Forces 14 118 13 [1,5,10,0,2,0,9,8,0,11,12,4,3] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step44088 : Forces 14 118 12 [1,5,10,0,2,0,9,8,0,11,0,4,3] [] Required := by
  refine splitGap ?_ step83036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step83037⟩, True.intro⟩, step83038⟩, True.intro⟩, True.intro⟩, step83039⟩, True.intro⟩, step83040⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44089 : Forces 14 118 12 [1,5,10,0,2,0,9,8,0,0,11,4,3] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step23466 : Forces 14 118 11 [1,5,10,0,2,0,9,8,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step44084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step44085⟩, True.intro⟩, step44086⟩, True.intro⟩, True.intro⟩, step44087⟩, step44088⟩, step44089⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23467 : Forces 14 118 11 [1,5,0,10,2,0,9,8,0,0,0,4,3] [] Required := by
  refine priced 9 [(1,p 0x6db64a4a0524e4c831439882c518828c2)] ?_
  decide +kernel

theorem step23468 : Forces 14 118 11 [1,5,0,0,2,10,9,8,0,0,0,4,3] [] Required := by
  refine priced 10001 [(714,p 0x6db6ca4a0524e252612928f34618828c2),(715,p 0xdb2a92940b1c318818c2)] ?_
  decide +kernel

theorem step23469 : Forces 14 118 11 [1,5,0,0,2,0,9,8,10,0,0,4,3] [] Required := by
  refine priced 5002 [(326,p 0x6db354916a40a51c992628f34518828c2),(109,p 0x6db354916a40a51c992628d2c518828c2),(217,p 0x6ca52868c628b1c318818c2)] ?_
  decide +kernel

theorem step44090 : Forces 14 118 12 [1,5,0,0,2,0,9,8,0,10,0,4,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step44091 : Forces 14 118 12 [1,5,11,0,2,0,9,8,0,10,0,4,3] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step44092 : Forces 14 118 12 [1,5,0,11,2,0,9,8,0,10,0,4,3] [] Required := by
  refine priced 34 [(1,p 0x366ad46cc4a0524e4c8314418834618828c2),(1,p 0x366ad46cb4a0524e4c831439882c518828c2),(1,p 0x366ad45ca4a04a4e44831431882c518820c2),(1,p 0x366ad454a4a04a4e447314318824418820c2)] ?_
  decide +kernel

theorem step44093 : Forces 14 118 12 [1,5,0,0,2,11,9,8,0,10,0,4,3] [] Required := by
  refine priced 10000 [(345,p 0x366ad46cc4a0524e292612929134618830c2),(1034,p 0xd9ab515292812938d2c318818c2)] ?_
  decide +kernel

theorem step44094 : Forces 14 118 12 [1,5,0,0,2,0,9,8,11,10,0,4,3] [] Required := by
  refine priced 10 [(1,p 0x1b356a1ab48b5a0992628f2c518828c2)] ?_
  decide +kernel

theorem step44095 : Forces 14 118 12 [1,5,0,0,2,0,9,8,0,10,11,4,3] [] Required := by
  refine priced 10003 [(290,p 0xd96940a49c990628f2c518828c2),(435,p 0xc94940a49c890628f2c518828c2),(145,p 0xc94940a49c890628d2c518828c2),(724,p 0x5494a078e628b1c318818c2)] ?_
  decide +kernel

theorem step23470 : Forces 14 118 11 [1,5,0,0,2,0,9,8,0,10,0,4,3] [] Required := by
  refine splitGap ?_ step44090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44091⟩, step44092⟩, True.intro⟩, step44093⟩, True.intro⟩, True.intro⟩, step44094⟩, True.intro⟩, step44095⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23471 : Forces 14 118 11 [1,5,0,0,2,0,9,8,0,0,10,4,3] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step12534 : Forces 14 118 10 [1,5,0,0,2,0,9,8,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step23465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23466⟩, step23467⟩, True.intro⟩, step23468⟩, True.intro⟩, True.intro⟩, step23469⟩, step23470⟩, step23471⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12535 : Forces 14 118 10 [1,5,0,0,2,0,0,8,9,0,0,4,3] [] Required := by
  refine priced 10002 [(135,p 0xdb66a9231482a992628f34618830c2),(541,p 0xdb66a9231482a992628f34518828c2),(135,p 0xdb66a922d482a992628f34518828c2),(405,p 0x1b294a2268c628b1c318818c2),(270,p 0x739c18c6)] ?_
  decide +kernel

theorem step23472 : Forces 14 118 11 [1,5,0,0,2,0,0,8,0,9,0,4,3] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a990628f34518828c2),(2,p 0xd9ab51529282688e628d24418820c2),(2,p 0x1ab59325282278c62891c318818c2)] ?_
  decide +kernel

theorem step44096 : Forces 14 118 12 [1,5,10,0,2,0,0,8,0,9,0,4,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step44097 : Forces 14 118 12 [1,5,10,11,2,0,0,8,0,9,0,4,3] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a99062873103186),(2,p 0x6cd5a8a9494134473143188),(2,p 0x6ad64c94a089e318a)] ?_
  decide +kernel

theorem step44098 : Forces 14 118 12 [1,5,10,0,2,11,0,8,0,9,0,4,3] [] Required := by
  refine priced 10004 [(323,p 0x366ad46cc4a0a92730939478c41862083102),(645,p 0x366ad45ca4a0990730839468a41852082902),(1935,p 0x16b5894a439ce)] ?_
  decide +kernel

theorem step83041 : Forces 14 118 13 [1,5,10,0,2,0,11,8,0,9,0,4,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step83042 : Forces 14 118 13 [1,5,10,12,2,0,11,8,0,9,0,4,3] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c99062873103186),(2,p 0x366ad454a4a04a4e4473143188),(2,p 0x1ab59325281e318a)] ?_
  decide +kernel

theorem step131015 : Forces 14 118 14 [1,5,10,0,2,12,11,8,0,9,0,4,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step131016 : Forces 14 118 14 [1,5,10,13,2,12,11,8,0,9,0,4,3] [] Required := by
  refine collision 0 5 5 8 31 ?_
  decide +kernel

theorem step131017 : Forces 14 118 14 [1,5,10,0,2,12,11,8,13,9,0,4,3] [] Required := by
  refine priced 11 [(1,p 0x1b356a1ab48b5a078c41852082902),(1,p 0x5ad6)] ?_
  decide +kernel

theorem step131018 : Forces 14 118 14 [1,5,10,0,2,12,11,8,0,9,13,4,3] [] Required := by
  refine priced 10003 [(667,p 0xb94940949c68a41852082902),(2000,p 0x5494a02908)] ?_
  decide +kernel

theorem step83043 : Forces 14 118 13 [1,5,10,0,2,12,11,8,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step131015 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131016⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131017⟩, True.intro⟩, step131018⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83044 : Forces 14 118 13 [1,5,10,0,2,0,11,8,12,9,0,4,3] [] Required := by
  refine priced 20 [(1,p 0xd9ab50d5a45ad04c931478c41852082902),(1,p 0xd9ab50d5a45ad04c931468a41852082902)] ?_
  decide +kernel

theorem step83045 : Forces 14 118 13 [1,5,10,0,2,0,11,8,0,9,12,4,3] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step44099 : Forces 14 118 12 [1,5,10,0,2,0,11,8,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step83041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step83042⟩, True.intro⟩, step83043⟩, True.intro⟩, True.intro⟩, step83044⟩, True.intro⟩, step83045⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44100 : Forces 14 118 12 [1,5,10,0,2,0,0,8,11,9,0,4,3] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c931468c41852082902)] ?_
  decide +kernel

theorem step44101 : Forces 14 118 12 [1,5,10,0,2,0,0,8,0,9,11,4,3] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step23473 : Forces 14 118 11 [1,5,10,0,2,0,0,8,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step44096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step44097⟩, True.intro⟩, step44098⟩, step44099⟩, True.intro⟩, step44100⟩, True.intro⟩, step44101⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23474 : Forces 14 118 11 [1,5,0,10,2,0,0,8,0,9,0,4,3] [] Required := by
  refine priced 40 [(2,p 0x6cd5a8d9694154c8314418834618828c2),(1,p 0x6cd5a8d9694154c831439882c518828c2),(1,p 0x6cd5a8b94941344731439882c518828c2),(1,p 0x16b5894a439ce)] ?_
  decide +kernel

theorem step44102 : Forces 14 118 12 [1,5,0,0,2,10,0,8,0,9,0,4,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step131019 : Forces 14 118 14 [1,5,11,0,2,10,0,8,0,9,0,4,3] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step131020 : Forces 14 118 14 [1,5,11,13,2,10,0,8,0,9,0,4,3] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step159737 : Forces 14 118 15 [1,5,11,0,2,10,13,8,0,9,0,4,3] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step159738 : Forces 14 118 15 [1,5,11,14,2,10,13,8,0,9,0,4,3] [] Required := by
  refine collision 0 4 5 8 31 ?_
  decide +kernel

theorem step159739 : Forces 14 118 15 [1,5,11,0,2,10,13,8,14,9,0,4,3] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step159740 : Forces 14 118 15 [1,5,11,0,2,10,13,8,0,9,14,4,3] [] Required := by
  refine collision 6 8 10 13 21 ?_
  decide +kernel

theorem step131021 : Forces 14 118 14 [1,5,11,0,2,10,13,8,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step159737 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step159738⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159739⟩, True.intro⟩, step159740⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step131022 : Forces 14 118 14 [1,5,11,0,2,10,0,8,13,9,0,4,3] [] Required := by
  refine priced 13 [(1,p 0x1b356a1ab48d5a0a92730939478c41862083102),(1,p 0xb5ac39ce)] ?_
  decide +kernel

theorem step131023 : Forces 14 118 14 [1,5,11,0,2,10,0,8,0,9,13,4,3] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step83046 : Forces 14 118 13 [1,5,11,0,2,10,0,8,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step131019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131020⟩, True.intro⟩, True.intro⟩, step131021⟩, True.intro⟩, step131022⟩, True.intro⟩, step131023⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44103 : Forces 14 118 12 [1,5,11,0,2,10,0,8,0,9,0,4,3] [] Required := by
  refine advance 4 6 ?_ step83046
  decide +kernel

theorem step44104 : Forces 14 118 12 [1,5,0,11,2,10,0,8,0,9,0,4,3] [] Required := by
  refine priced 34 [(1,p 0x366ad46cc4a0a92730839441c834618828c2),(1,p 0x366ad46cb4a0a92730839439c82c518828c2),(1,p 0x1b356a2e52504c839841ca2c518820c2),(1,p 0x1b356a2a52504c839839ca24418820c2)] ?_
  decide +kernel

theorem step44105 : Forces 14 118 12 [1,5,0,0,2,10,11,8,0,9,0,4,3] [] Required := by
  refine priced 10000 [(345,p 0x366ad46cc4a0524e292612929134618830c2),(1034,p 0xd9ab515292812938d2c318818c2)] ?_
  decide +kernel

theorem step44106 : Forces 14 118 12 [1,5,0,0,2,10,0,8,11,9,0,4,3] [] Required := by
  refine priced 10000 [(345,p 0x366ad435691ab41728e614728f34618830c2),(172,p 0x366ad435691ab41524e612728f34518828c2),(173,p 0x366ad4356916b41524e610728f34518828c2),(172,p 0x366ad4356916b41524e610728d34518828c2)] ?_
  decide +kernel

theorem step44107 : Forces 14 118 12 [1,5,0,0,2,10,0,8,0,9,11,4,3] [] Required := by
  refine priced 9999 [(476,p 0xd98941524e612729134618830c2),(238,p 0xa94941120e610728d24418820c2),(953,p 0x5494a088e730b1c318818c2)] ?_
  decide +kernel

theorem step23475 : Forces 14 118 11 [1,5,0,0,2,10,0,8,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step44102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44103⟩, step44104⟩, True.intro⟩, True.intro⟩, step44105⟩, True.intro⟩, step44106⟩, True.intro⟩, step44107⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44108 : Forces 14 118 12 [1,5,0,0,2,0,10,8,0,9,0,4,3] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step83047 : Forces 14 118 13 [1,5,11,0,2,0,10,8,0,9,0,4,3] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step83048 : Forces 14 118 13 [1,5,11,12,2,0,10,8,0,9,0,4,3] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c99062873103186),(2,p 0x366ad454a4a04a4e4473143188),(2,p 0x1ab59325281e318a)] ?_
  decide +kernel

theorem step131024 : Forces 14 118 14 [1,5,11,0,2,12,10,8,0,9,0,4,3] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step131025 : Forces 14 118 14 [1,5,11,13,2,12,10,8,0,9,0,4,3] [] Required := by
  refine collision 0 4 5 8 30 ?_
  decide +kernel

theorem step131026 : Forces 14 118 14 [1,5,11,0,2,12,10,8,13,9,0,4,3] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step131027 : Forces 14 118 14 [1,5,11,0,2,12,10,8,0,9,13,4,3] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step83049 : Forces 14 118 13 [1,5,11,0,2,12,10,8,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step131024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step131025⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step131026⟩, True.intro⟩, step131027⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83050 : Forces 14 118 13 [1,5,11,0,2,0,10,8,12,9,0,4,3] [] Required := by
  refine priced 20 [(1,p 0xd9ab50d5a45ad04c931478c41852082902),(1,p 0xd9ab50d5a45ad04c931468a41852082902)] ?_
  decide +kernel

theorem step83051 : Forces 14 118 13 [1,5,11,0,2,0,10,8,0,9,12,4,3] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step44109 : Forces 14 118 12 [1,5,11,0,2,0,10,8,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step83047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step83048⟩, True.intro⟩, step83049⟩, True.intro⟩, True.intro⟩, step83050⟩, True.intro⟩, step83051⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44110 : Forces 14 118 12 [1,5,0,11,2,0,10,8,0,9,0,4,3] [] Required := by
  refine priced 34 [(1,p 0x366ad46cc4a0524e4c8314418834618828c2),(1,p 0x366ad46cb4a0524e4c831439882c518828c2),(1,p 0x366ad45ca4a04a4e44831431882c518820c2),(1,p 0x366ad454a4a04a4e447314318824418820c2)] ?_
  decide +kernel

theorem step44111 : Forces 14 118 12 [1,5,0,0,2,11,10,8,0,9,0,4,3] [] Required := by
  refine priced 10003 [(278,p 0x366ad46cd4a0524e29261492913c618830c2),(69,p 0xd9ab515292812938d2c518828c2),(1042,p 0xd9ab515292812938d2c318818c2)] ?_
  decide +kernel

theorem step44112 : Forces 14 118 12 [1,5,0,0,2,0,10,8,11,9,0,4,3] [] Required := by
  refine priced 10 [(1,p 0x1b356a1ab48b5a0992628f2c518828c2)] ?_
  decide +kernel

theorem step44113 : Forces 14 118 12 [1,5,0,0,2,0,10,8,0,9,11,4,3] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step23476 : Forces 14 118 11 [1,5,0,0,2,0,10,8,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step44108 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44109⟩, step44110⟩, True.intro⟩, step44111⟩, True.intro⟩, True.intro⟩, step44112⟩, True.intro⟩, step44113⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23477 : Forces 14 118 11 [1,5,0,0,2,0,0,8,10,9,0,4,3] [] Required := by
  refine priced 20 [(1,p 0x6cd5a86ad22d682a992628f34518828c2),(1,p 0x6cd5a86ad22d682a990628d2c518828c2)] ?_
  decide +kernel

theorem step23478 : Forces 14 118 11 [1,5,0,0,2,0,0,8,0,9,10,4,3] [] Required := by
  refine priced 10003 [(667,p 0x1b2d282a890628f2c518828c2),(222,p 0x17292826890628d2c518828c2),(222,p 0x1525282288e628b1c318818c2),(445,p 0x1525282278c628b1c318818c2)] ?_
  decide +kernel

theorem step12536 : Forces 14 118 10 [1,5,0,0,2,0,0,8,0,9,0,4,3] [] Required := by
  refine splitGap ?_ step23472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23473⟩, step23474⟩, True.intro⟩, step23475⟩, step23476⟩, True.intro⟩, step23477⟩, True.intro⟩, step23478⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23479 : Forces 14 118 11 [1,5,0,0,2,0,0,8,0,0,9,4,3] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a990628f34518828c2),(2,p 0x6d529282688e628d24418820c2),(2,p 0x55325282278c62891c318818c2)] ?_
  decide +kernel

theorem step23480 : Forces 14 118 11 [1,5,10,0,2,0,0,8,0,0,9,4,3] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step23481 : Forces 14 118 11 [1,5,0,10,2,0,0,8,0,0,9,4,3] [] Required := by
  refine priced 10000 [(556,p 0x36d96941344831439882c518828c2),(555,p 0x36c94941344831439882c518828c2),(1111,p 0x25291e318c)] ?_
  decide +kernel

theorem step23482 : Forces 14 118 11 [1,5,0,0,2,10,0,8,0,0,9,4,3] [] Required := by
  refine priced 10002 [(515,p 0x36d9a941524e612729134618830c2),(73,p 0x36a94941120e60e728d24418820c2),(74,p 0x36a92941120e60e728d24318818c2),(220,p 0x195494a088e730b1c318818c2),(809,p 0x174c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step44114 : Forces 14 118 12 [1,5,0,0,2,0,10,8,0,0,9,4,3] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c990628f34518828c2),(2,p 0x36a94940949c88e628d24418820c2),(2,p 0x154c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step44115 : Forces 14 118 12 [1,5,11,0,2,0,10,8,0,0,9,4,3] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step44116 : Forces 14 118 12 [1,5,0,11,2,0,10,8,0,0,9,4,3] [] Required := by
  refine collision 3 5 10 12 13 ?_
  decide +kernel

theorem step44117 : Forces 14 118 12 [1,5,0,0,2,11,10,8,0,0,9,4,3] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step44118 : Forces 14 118 12 [1,5,0,0,2,0,10,8,11,0,9,4,3] [] Required := by
  refine priced 9999 [(833,p 0x1b354916a40a51c992628f2c518828c2),(834,p 0xa52868c628b1c318818c2)] ?_
  decide +kernel

theorem step44119 : Forces 14 118 12 [1,5,0,0,2,0,10,8,0,11,9,4,3] [] Required := by
  refine priced 10003 [(290,p 0xd96940a49c990628f2c518828c2),(435,p 0xc94940a49c890628f2c518828c2),(145,p 0xc94940a49c890628d2c518828c2),(724,p 0x5494a078e628b1c318818c2)] ?_
  decide +kernel

theorem step23483 : Forces 14 118 11 [1,5,0,0,2,0,10,8,0,0,9,4,3] [] Required := by
  refine splitGap ?_ step44114 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44115⟩, step44116⟩, True.intro⟩, step44117⟩, True.intro⟩, True.intro⟩, step44118⟩, step44119⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23484 : Forces 14 118 11 [1,5,0,0,2,0,0,8,10,0,9,4,3] [] Required := by
  refine priced 10002 [(422,p 0x366a9235482e992629134618830c2),(84,p 0x366a9235482e99262912c518828c2),(127,p 0x366a9235482e990628d2c518828c2),(126,p 0x2d4a2278c628b1c318818c2),(887,p 0x294a2268c628b1c318818c2)] ?_
  decide +kernel

theorem step23485 : Forces 14 118 11 [1,5,0,0,2,0,0,8,0,10,9,4,3] [] Required := by
  refine priced 10003 [(667,p 0x1b2d282a890628f2c518828c2),(222,p 0x17292826890628d2c518828c2),(222,p 0x1525282288e628b1c318818c2),(445,p 0x1525282278c628b1c318818c2)] ?_
  decide +kernel

theorem step12537 : Forces 14 118 10 [1,5,0,0,2,0,0,8,0,0,9,4,3] [] Required := by
  refine splitGap ?_ step23479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23480⟩, step23481⟩, True.intro⟩, step23482⟩, step23483⟩, True.intro⟩, step23484⟩, step23485⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5883 : Forces 14 118 9 [1,5,0,0,2,0,0,8,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step12530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12531⟩, step12532⟩, True.intro⟩, step12533⟩, step12534⟩, True.intro⟩, step12535⟩, step12536⟩, step12537⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5884 : Forces 14 118 9 [1,5,0,0,2,0,0,0,8,0,0,4,3] [] Required := by
  refine priced 10000 [(571,p 0x1b6cd524baa992628f34518828c2),(286,p 0x1b6cd524aa6890628d2c518828c2),(286,p 0x1b54a5249a278e628b1c318818c2),(286,p 0x1b54a5249a268c628b1c318818c2)] ?_
  decide +kernel

end Pure14L118
