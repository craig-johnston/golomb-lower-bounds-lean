import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31819 : Forces 14 118 11 [1,3,9,0,6,0,0,8,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d9694154c831478c41852082902),(2,p 0xdb6a94941344731468841842082102),(2,p 0xdaa99294113c63142108)] ?_
  decide +kernel

theorem step31820 : Forces 14 118 11 [1,3,9,10,6,0,0,8,0,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a99062873103186),(2,p 0xdb6a9494134473143188),(2,p 0x6d54c94a089e318a)] ?_
  decide +kernel

theorem step31821 : Forces 14 118 11 [1,3,9,0,6,10,0,8,0,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x2ea92948739c2108)] ?_
  decide +kernel

theorem step58818 : Forces 14 118 12 [1,3,9,0,6,0,10,8,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step58819 : Forces 14 118 12 [1,3,9,11,6,0,10,8,0,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c99062873103186),(2,p 0x6db54a4a04a4e4473143188),(2,p 0x1b55325281e318a)] ?_
  decide +kernel

theorem step58820 : Forces 14 118 12 [1,3,9,0,6,11,10,8,0,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x175494a42108)] ?_
  decide +kernel

theorem step165581 : Forces 14 118 15 [1,3,9,0,6,0,10,8,11,0,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step165582 : Forces 14 118 15 [1,3,9,14,6,0,10,8,11,0,0,5,2] [] Required := by
  refine collision 2 5 6 9 29 ?_
  decide +kernel

theorem step176025 : Forces 14 118 16 [1,3,9,0,6,14,10,8,11,0,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c78c41852082902),(2,p 0x36d94a48a52068841842082102),(2,p 0x6ca5282108)] ?_
  decide +kernel

theorem step176026 : Forces 14 118 16 [1,3,9,15,6,14,10,8,11,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 24 ?_
  decide +kernel

theorem step182169 : Forces 14 118 17 [1,3,9,0,6,14,10,8,11,15,0,5,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step182170 : Forces 14 118 17 [1,3,9,16,6,14,10,8,11,15,0,5,2] [] Required := by
  refine collision 1 5 7 10 34 ?_
  decide +kernel

theorem step182171 : Forces 14 118 17 [1,3,9,0,6,14,10,8,11,15,16,5,2] [] Required := by
  refine collision 4 8 9 13 38 ?_
  decide +kernel

theorem step176027 : Forces 14 118 16 [1,3,9,0,6,14,10,8,11,15,0,5,2] [] Required := by
  refine splitGap ?_ step182169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step182170⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step182171⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176028 : Forces 14 118 16 [1,3,9,0,6,14,10,8,11,0,15,5,2] [] Required := by
  refine collision 4 6 10 12 20 ?_
  decide +kernel

theorem step165583 : Forces 14 118 15 [1,3,9,0,6,14,10,8,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step176025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176026⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176027⟩, step176028⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176029 : Forces 14 118 16 [1,3,9,0,6,0,10,8,11,14,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step176030 : Forces 14 118 16 [1,3,9,15,6,0,10,8,11,14,0,5,2] [] Required := by
  refine collision 1 5 7 10 33 ?_
  decide +kernel

theorem step176031 : Forces 14 118 16 [1,3,9,0,6,15,10,8,11,14,0,5,2] [] Required := by
  refine collision 5 7 8 10 25 ?_
  decide +kernel

theorem step176032 : Forces 14 118 16 [1,3,9,0,6,0,10,8,11,14,15,5,2] [] Required := by
  refine collision 6 9 9 11 29 ?_
  decide +kernel

theorem step165584 : Forces 14 118 15 [1,3,9,0,6,0,10,8,11,14,0,5,2] [] Required := by
  refine splitGap ?_ step176029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176030⟩, True.intro⟩, step176031⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176032⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165585 : Forces 14 118 15 [1,3,9,0,6,0,10,8,11,0,14,5,2] [] Required := by
  refine collision 7 9 10 12 19 ?_
  decide +kernel

theorem step141426 : Forces 14 118 14 [1,3,9,0,6,0,10,8,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step165581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step165582⟩, True.intro⟩, step165583⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165584⟩, step165585⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100899 : Forces 14 118 13 [1,3,9,0,6,0,10,8,11,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step141426
  decide +kernel

theorem step58821 : Forces 14 118 12 [1,3,9,0,6,0,10,8,11,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step100899
  decide +kernel

theorem step58822 : Forces 14 118 12 [1,3,9,0,6,0,10,8,0,11,0,5,2] [] Required := by
  refine priced 10000 [(1111,p 0x366ad454a4a04a4e44831468a41852082902),(2222,p 0x16b5894a4318c),(1111,p 0xb5ac4a52),(1112,p 0x4a52)] ?_
  decide +kernel

theorem step58823 : Forces 14 118 12 [1,3,9,0,6,0,10,8,0,0,11,5,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step31822 : Forces 14 118 11 [1,3,9,0,6,0,10,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step58818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step58819⟩, True.intro⟩, step58820⟩, True.intro⟩, True.intro⟩, step58821⟩, step58822⟩, step58823⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58824 : Forces 14 118 12 [1,3,9,0,6,0,0,8,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c831478c41852082902),(2,p 0x6db294914a41344731468841842082102),(2,p 0xd94a5113c63142108)] ?_
  decide +kernel

theorem step58825 : Forces 14 118 12 [1,3,9,11,6,0,0,8,10,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a99062873103186),(2,p 0x6db294914a4134473143188),(2,p 0x6ca52889e318a)] ?_
  decide +kernel

theorem step58826 : Forces 14 118 12 [1,3,9,0,6,11,0,8,10,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0xb94a50739c2108)] ?_
  decide +kernel

theorem step165586 : Forces 14 118 15 [1,3,9,0,6,0,11,8,10,0,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step165587 : Forces 14 118 15 [1,3,9,14,6,0,11,8,10,0,0,5,2] [] Required := by
  refine collision 2 5 6 9 29 ?_
  decide +kernel

theorem step176033 : Forces 14 118 16 [1,3,9,0,6,14,11,8,10,0,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c78c41852082902),(2,p 0x36d94a48a52068841842082102),(2,p 0x6ca5282108)] ?_
  decide +kernel

theorem step176034 : Forces 14 118 16 [1,3,9,15,6,14,11,8,10,0,0,5,2] [] Required := by
  refine collision 1 5 5 8 33 ?_
  decide +kernel

theorem step176035 : Forces 14 118 16 [1,3,9,0,6,14,11,8,10,15,0,5,2] [] Required := by
  refine collision 5 7 8 10 25 ?_
  decide +kernel

theorem step176036 : Forces 14 118 16 [1,3,9,0,6,14,11,8,10,0,15,5,2] [] Required := by
  refine collision 4 6 10 12 20 ?_
  decide +kernel

theorem step165588 : Forces 14 118 15 [1,3,9,0,6,14,11,8,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step176033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176034⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176035⟩, step176036⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176037 : Forces 14 118 16 [1,3,9,0,6,0,11,8,10,14,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step176038 : Forces 14 118 16 [1,3,9,15,6,0,11,8,10,14,0,5,2] [] Required := by
  refine collision 2 4 8 10 24 ?_
  decide +kernel

theorem step176039 : Forces 14 118 16 [1,3,9,0,6,15,11,8,10,14,0,5,2] [] Required := by
  refine collision 4 7 7 10 32 ?_
  decide +kernel

theorem step176040 : Forces 14 118 16 [1,3,9,0,6,0,11,8,10,14,15,5,2] [] Required := by
  refine collision 6 9 9 11 29 ?_
  decide +kernel

theorem step165589 : Forces 14 118 15 [1,3,9,0,6,0,11,8,10,14,0,5,2] [] Required := by
  refine splitGap ?_ step176037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176038⟩, True.intro⟩, step176039⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176040⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165590 : Forces 14 118 15 [1,3,9,0,6,0,11,8,10,0,14,5,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step141427 : Forces 14 118 14 [1,3,9,0,6,0,11,8,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step165586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step165587⟩, True.intro⟩, step165588⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165589⟩, step165590⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100900 : Forces 14 118 13 [1,3,9,0,6,0,11,8,10,0,0,5,2] [] Required := by
  refine advance 0 3 ?_ step141427
  decide +kernel

theorem step58827 : Forces 14 118 12 [1,3,9,0,6,0,11,8,10,0,0,5,2] [] Required := by
  refine advance 1 3 ?_ step100900
  decide +kernel

theorem step165591 : Forces 14 118 15 [1,3,9,0,6,0,0,8,10,11,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4154c831478c41852082902),(2,p 0xd9ab51344731468841842082102),(2,p 0x1ab5913c63142108)] ?_
  decide +kernel

theorem step165592 : Forces 14 118 15 [1,3,9,14,6,0,0,8,10,11,0,5,2] [] Required := by
  refine collision 2 5 7 10 29 ?_
  decide +kernel

theorem step176041 : Forces 14 118 16 [1,3,9,0,6,14,0,8,10,11,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step176042 : Forces 14 118 16 [1,3,9,15,6,14,0,8,10,11,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step176043 : Forces 14 118 16 [1,3,9,0,6,14,15,8,10,11,0,5,2] [] Required := by
  refine collision 5 7 7 10 29 ?_
  decide +kernel

theorem step176044 : Forces 14 118 16 [1,3,9,0,6,14,0,8,10,11,15,5,2] [] Required := by
  refine collision 4 6 10 12 20 ?_
  decide +kernel

theorem step165593 : Forces 14 118 15 [1,3,9,0,6,14,0,8,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step176041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176042⟩, True.intro⟩, True.intro⟩, step176043⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176044⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176045 : Forces 14 118 16 [1,3,9,0,6,0,14,8,10,11,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step176046 : Forces 14 118 16 [1,3,9,15,6,0,14,8,10,11,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step176047 : Forces 14 118 16 [1,3,9,0,6,15,14,8,10,11,0,5,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step176048 : Forces 14 118 16 [1,3,9,0,6,0,14,8,10,11,15,5,2] [] Required := by
  refine collision 6 8 10 13 22 ?_
  decide +kernel

theorem step165594 : Forces 14 118 15 [1,3,9,0,6,0,14,8,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step176045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176046⟩, True.intro⟩, step176047⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176048⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165595 : Forces 14 118 15 [1,3,9,0,6,0,0,8,10,11,14,5,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step141428 : Forces 14 118 14 [1,3,9,0,6,0,0,8,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step165591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step165592⟩, True.intro⟩, step165593⟩, step165594⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165595⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100901 : Forces 14 118 13 [1,3,9,0,6,0,0,8,10,11,0,5,2] [] Required := by
  refine advance 0 3 ?_ step141428
  decide +kernel

theorem step58828 : Forces 14 118 12 [1,3,9,0,6,0,0,8,10,11,0,5,2] [] Required := by
  refine advance 1 3 ?_ step100901
  decide +kernel

theorem step58829 : Forces 14 118 12 [1,3,9,0,6,0,0,8,10,0,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step31823 : Forces 14 118 11 [1,3,9,0,6,0,0,8,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step58824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step58825⟩, True.intro⟩, step58826⟩, step58827⟩, True.intro⟩, True.intro⟩, step58828⟩, step58829⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31824 : Forces 14 118 11 [1,3,9,0,6,0,0,8,0,10,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a8b94941344731468a41852082902),(2,p 0x5ad625291e318c),(1,p 0x25291e318c)] ?_
  decide +kernel

theorem step31825 : Forces 14 118 11 [1,3,9,0,6,0,0,8,0,0,10,5,2] [] Required := by
  refine priced 2 [(1,p 0x2e99294113463142908)] ?_
  decide +kernel

theorem step17337 : Forces 14 118 10 [1,3,9,0,6,0,0,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step31819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step31820⟩, True.intro⟩, step31821⟩, step31822⟩, True.intro⟩, step31823⟩, step31824⟩, step31825⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31826 : Forces 14 118 11 [1,3,0,9,6,0,0,8,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d9694154c8314398834518828c2),(2,p 0xdb6a949413447314318824418820c2),(2,p 0x6d54c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step31827 : Forces 14 118 11 [1,3,10,9,6,0,0,8,0,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a99062873103186),(2,p 0xdb6a9494134473143188),(2,p 0x6d54c94a089e318a)] ?_
  decide +kernel

theorem step58830 : Forces 14 118 12 [1,3,0,9,6,10,0,8,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c834518828c2),(2,p 0x36daa52504c839839ca24418820c2),(2,p 0x1b55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step58831 : Forces 14 118 12 [1,3,11,9,6,10,0,8,0,0,0,5,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step58832 : Forces 14 118 12 [1,3,0,9,6,10,11,8,0,0,0,5,2] [] Required := by
  refine priced 9997 [(833,p 0x1b6db2d281493894984a4a34618830c2),(834,p 0x2e5294)] ?_
  decide +kernel

theorem step58833 : Forces 14 118 12 [1,3,0,9,6,10,0,8,11,0,0,5,2] [] Required := by
  refine priced 9997 [(167,p 0x36d9aa48d520a94730939441c834618830c2),(166,p 0x36d9aa48d520a92730939441c834618830c2),(334,p 0x36d9aa48b520a92730939441c834618830c2),(166,p 0x36d9aa48b520a92730839441c834618830c2)] ?_
  decide +kernel

theorem step100902 : Forces 14 118 13 [1,3,0,9,6,10,0,8,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step100903 : Forces 14 118 13 [1,3,12,9,6,10,0,8,0,11,0,5,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step100904 : Forces 14 118 13 [1,3,0,9,6,10,12,8,0,11,0,5,2] [] Required := by
  refine priced 9996 [(208,p 0xd9ab51b352814938a4984a4a34618830c2),(625,p 0x6cd5a8d96940a49c4a4c34618830c2)] ?_
  decide +kernel

theorem step100905 : Forces 14 118 13 [1,3,0,9,6,10,0,8,12,11,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step141429 : Forces 14 118 14 [1,3,0,9,6,10,0,8,0,11,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step141430 : Forces 14 118 14 [1,3,13,9,6,10,0,8,0,11,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step141431 : Forces 14 118 14 [1,3,0,9,6,10,13,8,0,11,12,5,2] [] Required := by
  refine collision 5 7 9 11 23 ?_
  decide +kernel

theorem step141432 : Forces 14 118 14 [1,3,0,9,6,10,0,8,13,11,12,5,2] [] Required := by
  refine priced 12 [(1,p 0xa92730839441c834618830c2)] ?_
  decide +kernel

theorem step100906 : Forces 14 118 13 [1,3,0,9,6,10,0,8,0,11,12,5,2] [] Required := by
  refine splitGap ?_ step141429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141430⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141431⟩, True.intro⟩, step141432⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58834 : Forces 14 118 12 [1,3,0,9,6,10,0,8,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step100902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100903⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100904⟩, True.intro⟩, step100905⟩, True.intro⟩, step100906⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58835 : Forces 14 118 12 [1,3,0,9,6,10,0,8,0,0,11,5,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step31828 : Forces 14 118 11 [1,3,0,9,6,10,0,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step58830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58831⟩, True.intro⟩, True.intro⟩, True.intro⟩, step58832⟩, True.intro⟩, step58833⟩, step58834⟩, step58835⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58836 : Forces 14 118 12 [1,3,0,9,6,0,10,8,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398834518828c2),(2,p 0x6db54a4a04a4e447314318824418820c2),(2,p 0x1b55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step58837 : Forces 14 118 12 [1,3,11,9,6,0,10,8,0,0,0,5,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step100907 : Forces 14 118 13 [1,3,0,9,6,11,10,8,0,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c4a4c34518828c2),(2,p 0x6db54a4a04a4e24418820c2),(2,p 0x36aa64a501c318818c2)] ?_
  decide +kernel

theorem step100908 : Forces 14 118 13 [1,3,12,9,6,11,10,8,0,0,0,5,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step100909 : Forces 14 118 13 [1,3,0,9,6,11,10,8,12,0,0,5,2] [] Required := by
  refine priced 10005 [(312,p 0x36d9aa48b520528e34618830c2),(313,p 0x36d9aa48b520528e34518828c2),(313,p 0x36d9aa48a520528e34518828c2)] ?_
  decide +kernel

theorem step141433 : Forces 14 118 14 [1,3,0,9,6,11,10,8,0,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step141434 : Forces 14 118 14 [1,3,13,9,6,11,10,8,0,12,0,5,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step141435 : Forces 14 118 14 [1,3,0,9,6,11,10,8,13,12,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step141436 : Forces 14 118 14 [1,3,0,9,6,11,10,8,0,12,13,5,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step100910 : Forces 14 118 13 [1,3,0,9,6,11,10,8,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step141433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141434⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141435⟩, True.intro⟩, step141436⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100911 : Forces 14 118 13 [1,3,0,9,6,11,10,8,0,0,12,5,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step58838 : Forces 14 118 12 [1,3,0,9,6,11,10,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step100907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100908⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100909⟩, step100910⟩, step100911⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100912 : Forces 14 118 13 [1,3,0,9,6,0,10,8,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step100913 : Forces 14 118 13 [1,3,12,9,6,0,10,8,11,0,0,5,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step100914 : Forces 14 118 13 [1,3,0,9,6,12,10,8,11,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step141437 : Forces 14 118 14 [1,3,0,9,6,0,10,8,11,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c8314398834518828c2),(2,p 0x366ad4447314318824418820c2),(2,p 0x356b1e318a1c318818c2)] ?_
  decide +kernel

theorem step141438 : Forces 14 118 14 [1,3,13,9,6,0,10,8,11,12,0,5,2] [] Required := by
  refine collision 1 5 7 10 31 ?_
  decide +kernel

theorem step141439 : Forces 14 118 14 [1,3,0,9,6,13,10,8,11,12,0,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step141440 : Forces 14 118 14 [1,3,0,9,6,0,10,8,11,12,13,5,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step100915 : Forces 14 118 13 [1,3,0,9,6,0,10,8,11,12,0,5,2] [] Required := by
  refine splitGap ?_ step141437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141438⟩, True.intro⟩, True.intro⟩, step141439⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141440⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100916 : Forces 14 118 13 [1,3,0,9,6,0,10,8,11,0,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step58839 : Forces 14 118 12 [1,3,0,9,6,0,10,8,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step100912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100913⟩, True.intro⟩, True.intro⟩, step100914⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100915⟩, step100916⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100917 : Forces 14 118 13 [1,3,0,9,6,0,10,8,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step100918 : Forces 14 118 13 [1,3,12,9,6,0,10,8,0,11,0,5,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step100919 : Forces 14 118 13 [1,3,0,9,6,12,10,8,0,11,0,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step141441 : Forces 14 118 14 [1,3,0,9,6,0,10,8,12,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c8314398834518828c2),(2,p 0x366ad4447314318824418820c2),(2,p 0x356b1e318a1c318818c2)] ?_
  decide +kernel

theorem step141442 : Forces 14 118 14 [1,3,13,9,6,0,10,8,12,11,0,5,2] [] Required := by
  refine collision 1 5 7 10 31 ?_
  decide +kernel

theorem step141443 : Forces 14 118 14 [1,3,0,9,6,13,10,8,12,11,0,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step141444 : Forces 14 118 14 [1,3,0,9,6,0,10,8,12,11,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step100920 : Forces 14 118 13 [1,3,0,9,6,0,10,8,12,11,0,5,2] [] Required := by
  refine splitGap ?_ step141441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141442⟩, True.intro⟩, True.intro⟩, step141443⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141444⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141445 : Forces 14 118 14 [1,3,0,9,6,0,10,8,0,11,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step141446 : Forces 14 118 14 [1,3,13,9,6,0,10,8,0,11,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step141447 : Forces 14 118 14 [1,3,0,9,6,13,10,8,0,11,12,5,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step141448 : Forces 14 118 14 [1,3,0,9,6,0,10,8,13,11,12,5,2] [] Required := by
  refine priced 9999 [(1111,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step100921 : Forces 14 118 13 [1,3,0,9,6,0,10,8,0,11,12,5,2] [] Required := by
  refine splitGap ?_ step141445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141446⟩, True.intro⟩, True.intro⟩, step141447⟩, True.intro⟩, True.intro⟩, step141448⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58840 : Forces 14 118 12 [1,3,0,9,6,0,10,8,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step100917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100918⟩, True.intro⟩, True.intro⟩, step100919⟩, True.intro⟩, True.intro⟩, step100920⟩, True.intro⟩, step100921⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58841 : Forces 14 118 12 [1,3,0,9,6,0,10,8,0,0,11,5,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step31829 : Forces 14 118 11 [1,3,0,9,6,0,10,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step58836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58837⟩, True.intro⟩, True.intro⟩, step58838⟩, True.intro⟩, True.intro⟩, step58839⟩, step58840⟩, step58841⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58842 : Forces 14 118 12 [1,3,0,9,6,0,0,8,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c8314398834518828c2),(2,p 0x6db294914a413447314318824418820c2),(2,p 0x6ca52889e318a1c318818c2)] ?_
  decide +kernel

theorem step58843 : Forces 14 118 12 [1,3,11,9,6,0,0,8,10,0,0,5,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step58844 : Forces 14 118 12 [1,3,0,9,6,11,0,8,10,0,0,5,2] [] Required := by
  refine priced 9997 [(167,p 0x36d9aa48d520a94730939441c834618830c2),(166,p 0x36d9aa48d520a92730939441c834618830c2),(334,p 0x36d9aa48b520a92730939441c834618830c2),(166,p 0x36d9aa48b520a92730839441c834618830c2)] ?_
  decide +kernel

theorem step100922 : Forces 14 118 13 [1,3,0,9,6,0,11,8,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step100923 : Forces 14 118 13 [1,3,12,9,6,0,11,8,10,0,0,5,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step100924 : Forces 14 118 13 [1,3,0,9,6,12,11,8,10,0,0,5,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step141449 : Forces 14 118 14 [1,3,0,9,6,0,11,8,10,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c8314398834518828c2),(2,p 0x366ad4447314318824418820c2),(2,p 0x356b1e318a1c318818c2)] ?_
  decide +kernel

theorem step141450 : Forces 14 118 14 [1,3,13,9,6,0,11,8,10,12,0,5,2] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step141451 : Forces 14 118 14 [1,3,0,9,6,13,11,8,10,12,0,5,2] [] Required := by
  refine collision 4 7 7 10 30 ?_
  decide +kernel

theorem step141452 : Forces 14 118 14 [1,3,0,9,6,0,11,8,10,12,13,5,2] [] Required := by
  refine collision 7 9 10 12 18 ?_
  decide +kernel

theorem step100925 : Forces 14 118 13 [1,3,0,9,6,0,11,8,10,12,0,5,2] [] Required := by
  refine splitGap ?_ step141449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141450⟩, True.intro⟩, True.intro⟩, step141451⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141452⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100926 : Forces 14 118 13 [1,3,0,9,6,0,11,8,10,0,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step58845 : Forces 14 118 12 [1,3,0,9,6,0,11,8,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step100922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100923⟩, True.intro⟩, True.intro⟩, step100924⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100925⟩, step100926⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58846 : Forces 14 118 12 [1,3,0,9,6,0,0,8,10,11,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c8314398834518828c2)] ?_
  decide +kernel

theorem step58847 : Forces 14 118 12 [1,3,0,9,6,0,0,8,10,0,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step31830 : Forces 14 118 11 [1,3,0,9,6,0,0,8,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step58842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58843⟩, True.intro⟩, True.intro⟩, step58844⟩, step58845⟩, True.intro⟩, True.intro⟩, step58846⟩, step58847⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58848 : Forces 14 118 12 [1,3,0,9,6,0,0,8,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c8314398834518828c2),(2,p 0x6cd5a8a949413447314318824418820c2),(2,p 0x6ad64c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step58849 : Forces 14 118 12 [1,3,11,9,6,0,0,8,0,10,0,5,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step100927 : Forces 14 118 13 [1,3,0,9,6,11,0,8,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step100928 : Forces 14 118 13 [1,3,12,9,6,11,0,8,0,10,0,5,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step141453 : Forces 14 118 14 [1,3,0,9,6,11,12,8,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step141454 : Forces 14 118 14 [1,3,13,9,6,11,12,8,0,10,0,5,2] [] Required := by
  refine collision 1 5 5 8 31 ?_
  decide +kernel

theorem step141455 : Forces 14 118 14 [1,3,0,9,6,11,12,8,13,10,0,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step141456 : Forces 14 118 14 [1,3,0,9,6,11,12,8,0,10,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step100929 : Forces 14 118 13 [1,3,0,9,6,11,12,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step141453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141454⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141455⟩, True.intro⟩, step141456⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100930 : Forces 14 118 13 [1,3,0,9,6,11,0,8,12,10,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step100931 : Forces 14 118 13 [1,3,0,9,6,11,0,8,0,10,12,5,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step58850 : Forces 14 118 12 [1,3,0,9,6,11,0,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step100927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100928⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100929⟩, True.intro⟩, step100930⟩, True.intro⟩, step100931⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100932 : Forces 14 118 13 [1,3,0,9,6,0,11,8,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step100933 : Forces 14 118 13 [1,3,12,9,6,0,11,8,0,10,0,5,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step141457 : Forces 14 118 14 [1,3,0,9,6,12,11,8,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step141458 : Forces 14 118 14 [1,3,13,9,6,12,11,8,0,10,0,5,2] [] Required := by
  refine collision 1 5 5 8 31 ?_
  decide +kernel

theorem step141459 : Forces 14 118 14 [1,3,0,9,6,12,11,8,13,10,0,5,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step141460 : Forces 14 118 14 [1,3,0,9,6,12,11,8,0,10,13,5,2] [] Required := by
  refine collision 4 6 10 12 18 ?_
  decide +kernel

theorem step100934 : Forces 14 118 13 [1,3,0,9,6,12,11,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step141457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141458⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141459⟩, True.intro⟩, step141460⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100935 : Forces 14 118 13 [1,3,0,9,6,0,11,8,12,10,0,5,2] [] Required := by
  refine priced 28 [(1,p 0xd9ab50d5a45ad04c8314418834518828c2),(1,p 0xd9ab50d5a45ad04c831439882c518828c2),(1,p 0x6cd5a862d244831439882c518828c2)] ?_
  decide +kernel

theorem step100936 : Forces 14 118 13 [1,3,0,9,6,0,11,8,0,10,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step58851 : Forces 14 118 12 [1,3,0,9,6,0,11,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step100932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100933⟩, True.intro⟩, True.intro⟩, step100934⟩, True.intro⟩, True.intro⟩, step100935⟩, True.intro⟩, step100936⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58852 : Forces 14 118 12 [1,3,0,9,6,0,0,8,11,10,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c8314398834518828c2)] ?_
  decide +kernel

theorem step100937 : Forces 14 118 13 [1,3,0,9,6,0,0,8,0,10,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd9694154c8314398834518828c2),(2,p 0xa949413447314318824418820c2),(2,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step100938 : Forces 14 118 13 [1,3,12,9,6,0,0,8,0,10,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step100939 : Forces 14 118 13 [1,3,0,9,6,12,0,8,0,10,11,5,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step141461 : Forces 14 118 14 [1,3,0,9,6,0,12,8,0,10,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step141462 : Forces 14 118 14 [1,3,13,9,6,0,12,8,0,10,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step141463 : Forces 14 118 14 [1,3,0,9,6,13,12,8,0,10,11,5,2] [] Required := by
  refine collision 3 6 9 13 28 ?_
  decide +kernel

theorem step141464 : Forces 14 118 14 [1,3,0,9,6,0,12,8,13,10,11,5,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step100940 : Forces 14 118 13 [1,3,0,9,6,0,12,8,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step141461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141462⟩, True.intro⟩, True.intro⟩, step141463⟩, True.intro⟩, True.intro⟩, step141464⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100941 : Forces 14 118 13 [1,3,0,9,6,0,0,8,12,10,11,5,2] [] Required := by
  refine priced 10 [(1,p 0x154c8314398834518828c2)] ?_
  decide +kernel

theorem step58853 : Forces 14 118 12 [1,3,0,9,6,0,0,8,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step100937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100938⟩, True.intro⟩, True.intro⟩, step100939⟩, step100940⟩, True.intro⟩, step100941⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31831 : Forces 14 118 11 [1,3,0,9,6,0,0,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step58848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58849⟩, True.intro⟩, True.intro⟩, step58850⟩, step58851⟩, True.intro⟩, step58852⟩, True.intro⟩, step58853⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31832 : Forces 14 118 11 [1,3,0,9,6,0,0,8,0,0,10,5,2] [] Required := by
  refine collision 3 5 10 12 15 ?_
  decide +kernel

theorem step17338 : Forces 14 118 10 [1,3,0,9,6,0,0,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step31826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31827⟩, True.intro⟩, True.intro⟩, step31828⟩, step31829⟩, True.intro⟩, step31830⟩, step31831⟩, step31832⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31833 : Forces 14 118 11 [1,3,0,0,6,9,0,8,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96941524e610728f34518828c2),(2,p 0xdb6a94941320e60e728d24418820c2),(2,p 0x6d54c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step31834 : Forces 14 118 11 [1,3,10,0,6,9,0,8,0,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x2ea92948739c2108)] ?_
  decide +kernel

theorem step58854 : Forces 14 118 12 [1,3,0,10,6,9,0,8,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c834518828c2),(2,p 0x36daa52504c839839ca24418820c2),(2,p 0x1b55325282239cc1c318818c2)] ?_
  decide +kernel

theorem step58855 : Forces 14 118 12 [1,3,11,10,6,9,0,8,0,0,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step58856 : Forces 14 118 12 [1,3,0,10,6,9,11,8,0,0,0,5,2] [] Required := by
  refine priced 9997 [(833,p 0x1b6db2d281493894984a4a34618830c2),(834,p 0x2e5294)] ?_
  decide +kernel

theorem step58857 : Forces 14 118 12 [1,3,0,10,6,9,0,8,11,0,0,5,2] [] Required := by
  refine priced 9997 [(167,p 0x36d9aa48d520a94730939441c834618830c2),(166,p 0x36d9aa48d520a92730939441c834618830c2),(334,p 0x36d9aa48b520a92730939441c834618830c2),(166,p 0x36d9aa48b520a92730839441c834618830c2)] ?_
  decide +kernel

theorem step100942 : Forces 14 118 13 [1,3,0,10,6,9,0,8,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step100943 : Forces 14 118 13 [1,3,12,10,6,9,0,8,0,11,0,5,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step100944 : Forces 14 118 13 [1,3,0,10,6,9,12,8,0,11,0,5,2] [] Required := by
  refine priced 9997 [(417,p 0xd9ab51b31281493894984a4a34618830c2),(416,p 0x6cd5a8d96940a49c4a4c34618830c2)] ?_
  decide +kernel

theorem step100945 : Forces 14 118 13 [1,3,0,10,6,9,0,8,12,11,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step141465 : Forces 14 118 14 [1,3,0,10,6,9,0,8,0,11,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cb4a0a92730839439c834518828c2),(2,p 0x2a52504c839839ca24418820c2),(2,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step141466 : Forces 14 118 14 [1,3,13,10,6,9,0,8,0,11,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step141467 : Forces 14 118 14 [1,3,0,10,6,9,13,8,0,11,12,5,2] [] Required := by
  refine collision 5 8 9 13 30 ?_
  decide +kernel

theorem step141468 : Forces 14 118 14 [1,3,0,10,6,9,0,8,13,11,12,5,2] [] Required := by
  refine priced 12 [(1,p 0xa92730839441c834618830c2)] ?_
  decide +kernel

theorem step100946 : Forces 14 118 13 [1,3,0,10,6,9,0,8,0,11,12,5,2] [] Required := by
  refine splitGap ?_ step141465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141466⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141467⟩, True.intro⟩, step141468⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58858 : Forces 14 118 12 [1,3,0,10,6,9,0,8,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step100942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100943⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100944⟩, True.intro⟩, step100945⟩, True.intro⟩, step100946⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58859 : Forces 14 118 12 [1,3,0,10,6,9,0,8,0,0,11,5,2] [] Required := by
  refine collision 3 5 10 12 16 ?_
  decide +kernel

theorem step31835 : Forces 14 118 11 [1,3,0,10,6,9,0,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step58854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58855⟩, True.intro⟩, True.intro⟩, True.intro⟩, step58856⟩, True.intro⟩, step58857⟩, step58858⟩, step58859⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58860 : Forces 14 118 12 [1,3,0,0,6,9,10,8,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36db65a50292712930f34518828c2),(2,p 0x1b6d5292812938d24418820c2),(2,p 0xdaa99294091c318818c2)] ?_
  decide +kernel

theorem step58861 : Forces 14 118 12 [1,3,11,0,6,9,10,8,0,0,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step100947 : Forces 14 118 13 [1,3,0,11,6,9,10,8,0,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c4a4c34518828c2),(2,p 0x6db54a4a04a4e24418820c2),(2,p 0x36aa64a501c318818c2)] ?_
  decide +kernel

theorem step100948 : Forces 14 118 13 [1,3,12,11,6,9,10,8,0,0,0,5,2] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step100949 : Forces 14 118 13 [1,3,0,11,6,9,10,8,12,0,0,5,2] [] Required := by
  refine priced 10005 [(312,p 0x36d9aa48b520528e34618830c2),(313,p 0x36d9aa48b520528e34518828c2),(313,p 0x36d9aa48a520528e34518828c2)] ?_
  decide +kernel

theorem step141469 : Forces 14 118 14 [1,3,0,11,6,9,10,8,0,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step141470 : Forces 14 118 14 [1,3,13,11,6,9,10,8,0,12,0,5,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step141471 : Forces 14 118 14 [1,3,0,11,6,9,10,8,13,12,0,5,2] [] Required := by
  refine collision 4 7 8 10 25 ?_
  decide +kernel

theorem step141472 : Forces 14 118 14 [1,3,0,11,6,9,10,8,0,12,13,5,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step100950 : Forces 14 118 13 [1,3,0,11,6,9,10,8,0,12,0,5,2] [] Required := by
  refine splitGap ?_ step141469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141470⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141471⟩, True.intro⟩, step141472⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100951 : Forces 14 118 13 [1,3,0,11,6,9,10,8,0,0,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step58862 : Forces 14 118 12 [1,3,0,11,6,9,10,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step100947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100948⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100949⟩, step100950⟩, step100951⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58863 : Forces 14 118 12 [1,3,0,0,6,9,10,8,11,0,0,5,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step100952 : Forces 14 118 13 [1,3,0,0,6,9,10,8,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step100953 : Forces 14 118 13 [1,3,12,0,6,9,10,8,0,11,0,5,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step100954 : Forces 14 118 13 [1,3,0,12,6,9,10,8,0,11,0,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step141473 : Forces 14 118 14 [1,3,0,0,6,9,10,8,12,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step165596 : Forces 14 118 15 [1,3,13,0,6,9,10,8,12,11,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step165597 : Forces 14 118 15 [1,3,13,14,6,9,10,8,12,11,0,5,2] [] Required := by
  refine collision 0 4 7 10 31 ?_
  decide +kernel

theorem step165598 : Forces 14 118 15 [1,3,13,0,6,9,10,8,12,11,14,5,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step141474 : Forces 14 118 14 [1,3,13,0,6,9,10,8,12,11,0,5,2] [] Required := by
  refine splitGap ?_ step165596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step165597⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165598⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141475 : Forces 14 118 14 [1,3,0,13,6,9,10,8,12,11,0,5,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step141476 : Forces 14 118 14 [1,3,0,0,6,9,10,8,12,11,13,5,2] [] Required := by
  refine collision 7 9 10 13 20 ?_
  decide +kernel

theorem step100955 : Forces 14 118 13 [1,3,0,0,6,9,10,8,12,11,0,5,2] [] Required := by
  refine splitGap ?_ step141473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141474⟩, step141475⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141476⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100956 : Forces 14 118 13 [1,3,0,0,6,9,10,8,0,11,12,5,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step58864 : Forces 14 118 12 [1,3,0,0,6,9,10,8,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step100952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100953⟩, step100954⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100955⟩, True.intro⟩, step100956⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58865 : Forces 14 118 12 [1,3,0,0,6,9,10,8,0,0,11,5,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step31836 : Forces 14 118 11 [1,3,0,0,6,9,10,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step58860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58861⟩, step58862⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step58863⟩, step58864⟩, step58865⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58866 : Forces 14 118 12 [1,3,0,0,6,9,0,8,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e610728f34518828c2),(2,p 0x6db294914a41320e60e728d24418820c2),(2,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step58867 : Forces 14 118 12 [1,3,11,0,6,9,0,8,10,0,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step58868 : Forces 14 118 12 [1,3,0,11,6,9,0,8,10,0,0,5,2] [] Required := by
  refine priced 9997 [(167,p 0x36d9aa48d520a94730939441c834618830c2),(166,p 0x36d9aa48d520a92730939441c834618830c2),(334,p 0x36d9aa48b520a92730939441c834618830c2),(166,p 0x36d9aa48b520a92730839441c834618830c2)] ?_
  decide +kernel

theorem step100957 : Forces 14 118 13 [1,3,0,0,6,9,11,8,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step100958 : Forces 14 118 13 [1,3,12,0,6,9,11,8,10,0,0,5,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step100959 : Forces 14 118 13 [1,3,0,12,6,9,11,8,10,0,0,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step141477 : Forces 14 118 14 [1,3,0,0,6,9,11,8,10,12,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step165599 : Forces 14 118 15 [1,3,13,0,6,9,11,8,10,12,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step165600 : Forces 14 118 15 [1,3,13,14,6,9,11,8,10,12,0,5,2] [] Required := by
  refine collision 1 4 7 10 30 ?_
  decide +kernel

theorem step165601 : Forces 14 118 15 [1,3,13,0,6,9,11,8,10,12,14,5,2] [] Required := by
  refine collision 6 8 10 12 19 ?_
  decide +kernel

theorem step141478 : Forces 14 118 14 [1,3,13,0,6,9,11,8,10,12,0,5,2] [] Required := by
  refine splitGap ?_ step165599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step165600⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165601⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141479 : Forces 14 118 14 [1,3,0,13,6,9,11,8,10,12,0,5,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step141480 : Forces 14 118 14 [1,3,0,0,6,9,11,8,10,12,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step100960 : Forces 14 118 13 [1,3,0,0,6,9,11,8,10,12,0,5,2] [] Required := by
  refine splitGap ?_ step141477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141478⟩, step141479⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141480⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100961 : Forces 14 118 13 [1,3,0,0,6,9,11,8,10,0,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step58869 : Forces 14 118 12 [1,3,0,0,6,9,11,8,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step100957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100958⟩, step100959⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100960⟩, step100961⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100962 : Forces 14 118 13 [1,3,0,0,6,9,0,8,10,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e610728f34518828c2),(2,p 0xd9ab51320e60e728d24418820c2),(2,p 0xd5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step100963 : Forces 14 118 13 [1,3,12,0,6,9,0,8,10,11,0,5,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step100964 : Forces 14 118 13 [1,3,0,12,6,9,0,8,10,11,0,5,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step100965 : Forces 14 118 13 [1,3,0,0,6,9,12,8,10,11,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step141481 : Forces 14 118 14 [1,3,0,0,6,9,0,8,10,11,12,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1524e610728f34518828c2),(2,p 0x1320e60e728d24418820c2),(2,p 0x88e73091c318818c2)] ?_
  decide +kernel

theorem step141482 : Forces 14 118 14 [1,3,13,0,6,9,0,8,10,11,12,5,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step141483 : Forces 14 118 14 [1,3,0,13,6,9,0,8,10,11,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step141484 : Forces 14 118 14 [1,3,0,0,6,9,13,8,10,11,12,5,2] [] Required := by
  refine collision 5 8 9 13 30 ?_
  decide +kernel

theorem step100966 : Forces 14 118 13 [1,3,0,0,6,9,0,8,10,11,12,5,2] [] Required := by
  refine splitGap ?_ step141481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141482⟩, step141483⟩, True.intro⟩, True.intro⟩, step141484⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58870 : Forces 14 118 12 [1,3,0,0,6,9,0,8,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step100962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100963⟩, step100964⟩, True.intro⟩, True.intro⟩, step100965⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100966⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58871 : Forces 14 118 12 [1,3,0,0,6,9,0,8,10,0,11,5,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step31837 : Forces 14 118 11 [1,3,0,0,6,9,0,8,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step58866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58867⟩, step58868⟩, True.intro⟩, True.intro⟩, step58869⟩, True.intro⟩, True.intro⟩, step58870⟩, step58871⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58872 : Forces 14 118 12 [1,3,0,0,6,9,0,8,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step58873 : Forces 14 118 12 [1,3,11,0,6,9,0,8,0,10,0,5,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step100967 : Forces 14 118 13 [1,3,0,11,6,9,0,8,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step100968 : Forces 14 118 13 [1,3,12,11,6,9,0,8,0,10,0,5,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step141485 : Forces 14 118 14 [1,3,0,11,6,9,12,8,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step141486 : Forces 14 118 14 [1,3,13,11,6,9,12,8,0,10,0,5,2] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step141487 : Forces 14 118 14 [1,3,0,11,6,9,12,8,13,10,0,5,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step141488 : Forces 14 118 14 [1,3,0,11,6,9,12,8,0,10,13,5,2] [] Required := by
  refine collision 6 8 10 13 20 ?_
  decide +kernel

theorem step100969 : Forces 14 118 13 [1,3,0,11,6,9,12,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step141485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141486⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141487⟩, True.intro⟩, step141488⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100970 : Forces 14 118 13 [1,3,0,11,6,9,0,8,12,10,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step100971 : Forces 14 118 13 [1,3,0,11,6,9,0,8,0,10,12,5,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step58874 : Forces 14 118 12 [1,3,0,11,6,9,0,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step100967 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100968⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100969⟩, True.intro⟩, step100970⟩, True.intro⟩, step100971⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100972 : Forces 14 118 13 [1,3,0,0,6,9,11,8,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step100973 : Forces 14 118 13 [1,3,12,0,6,9,11,8,0,10,0,5,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step141489 : Forces 14 118 14 [1,3,0,12,6,9,11,8,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step141490 : Forces 14 118 14 [1,3,13,12,6,9,11,8,0,10,0,5,2] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step141491 : Forces 14 118 14 [1,3,0,12,6,9,11,8,13,10,0,5,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034618830c2)] ?_
  decide +kernel

theorem step141492 : Forces 14 118 14 [1,3,0,12,6,9,11,8,0,10,13,5,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step100974 : Forces 14 118 13 [1,3,0,12,6,9,11,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step141489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141490⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141491⟩, True.intro⟩, step141492⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100975 : Forces 14 118 13 [1,3,0,0,6,9,11,8,12,10,0,5,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step100976 : Forces 14 118 13 [1,3,0,0,6,9,11,8,0,10,12,5,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step58875 : Forces 14 118 12 [1,3,0,0,6,9,11,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step100972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100973⟩, step100974⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100975⟩, True.intro⟩, step100976⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100977 : Forces 14 118 13 [1,3,0,0,6,9,0,8,11,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e610728f34518828c2),(2,p 0xd9ab51320e60e728d24418820c2),(2,p 0xd5ac88e73091c318818c2)] ?_
  decide +kernel

theorem step100978 : Forces 14 118 13 [1,3,12,0,6,9,0,8,11,10,0,5,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step100979 : Forces 14 118 13 [1,3,0,12,6,9,0,8,11,10,0,5,2] [] Required := by
  refine priced 9998 [(556,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(277,p 0x1b356a1ab48d5a0a92730839439c834618830c2)] ?_
  decide +kernel

theorem step100980 : Forces 14 118 13 [1,3,0,0,6,9,12,8,11,10,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step100981 : Forces 14 118 13 [1,3,0,0,6,9,0,8,11,10,12,5,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step58876 : Forces 14 118 12 [1,3,0,0,6,9,0,8,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step100977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100978⟩, step100979⟩, True.intro⟩, True.intro⟩, step100980⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100981⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100982 : Forces 14 118 13 [1,3,0,0,6,9,0,8,0,10,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0xd96941524e610728f34518828c2),(2,p 0xa94941320e60e728d24418820c2),(2,p 0x4c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step100983 : Forces 14 118 13 [1,3,12,0,6,9,0,8,0,10,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step100984 : Forces 14 118 13 [1,3,0,12,6,9,0,8,0,10,11,5,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step100985 : Forces 14 118 13 [1,3,0,0,6,9,12,8,0,10,11,5,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step141493 : Forces 14 118 14 [1,3,0,0,6,9,0,8,12,10,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x1524e610728f34518828c2),(2,p 0x1320e60e728d24418820c2),(2,p 0x88e73091c318818c2)] ?_
  decide +kernel

theorem step141494 : Forces 14 118 14 [1,3,13,0,6,9,0,8,12,10,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step141495 : Forces 14 118 14 [1,3,0,13,6,9,0,8,12,10,11,5,2] [] Required := by
  refine collision 3 6 9 13 28 ?_
  decide +kernel

theorem step141496 : Forces 14 118 14 [1,3,0,0,6,9,13,8,12,10,11,5,2] [] Required := by
  refine collision 4 7 9 13 28 ?_
  decide +kernel

theorem step100986 : Forces 14 118 13 [1,3,0,0,6,9,0,8,12,10,11,5,2] [] Required := by
  refine splitGap ?_ step141493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141494⟩, step141495⟩, True.intro⟩, True.intro⟩, step141496⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58877 : Forces 14 118 12 [1,3,0,0,6,9,0,8,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step100982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100983⟩, step100984⟩, True.intro⟩, True.intro⟩, step100985⟩, True.intro⟩, step100986⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31838 : Forces 14 118 11 [1,3,0,0,6,9,0,8,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step58872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58873⟩, step58874⟩, True.intro⟩, True.intro⟩, step58875⟩, True.intro⟩, step58876⟩, True.intro⟩, step58877⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31839 : Forces 14 118 11 [1,3,0,0,6,9,0,8,0,0,10,5,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step17339 : Forces 14 118 10 [1,3,0,0,6,9,0,8,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step31833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31834⟩, step31835⟩, True.intro⟩, True.intro⟩, step31836⟩, True.intro⟩, step31837⟩, step31838⟩, step31839⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
