import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step37829 : Forces 14 118 11 [1,6,8,0,4,0,0,9,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d9694154c831478c41852082902),(2,p 0xdb6a94941344731468841842082102),(2,p 0xdaa99294113c63142108)] ?_
  decide +kernel

theorem step37830 : Forces 14 118 11 [1,6,8,10,4,0,0,9,0,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step37831 : Forces 14 118 11 [1,6,8,0,4,10,0,9,0,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step71322 : Forces 14 118 12 [1,6,8,0,4,0,10,9,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step71323 : Forces 14 118 12 [1,6,8,11,4,0,10,9,0,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step71324 : Forces 14 118 12 [1,6,8,0,4,11,10,9,0,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step118066 : Forces 14 118 13 [1,6,8,0,4,0,10,9,11,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step118067 : Forces 14 118 13 [1,6,8,12,4,0,10,9,11,0,0,3,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step152667 : Forces 14 118 14 [1,6,8,0,4,12,10,9,11,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c78c41852082902),(2,p 0x36d94a48a52068841842082102),(2,p 0x6ca5282108)] ?_
  decide +kernel

theorem step152668 : Forces 14 118 14 [1,6,8,13,4,12,10,9,11,0,0,3,2] [] Required := by
  refine collision 1 5 5 8 31 ?_
  decide +kernel

theorem step185874 : Forces 14 118 18 [1,6,8,0,4,12,10,9,11,13,0,3,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185875 : Forces 14 118 18 [1,6,8,17,4,12,10,9,11,13,0,3,2] [] Required := by
  refine collision 3 6 7 10 33 ?_
  decide +kernel

theorem step185876 : Forces 14 118 18 [1,6,8,0,4,12,10,9,11,13,17,3,2] [] Required := by
  refine collision 5 7 10 13 22 ?_
  decide +kernel

theorem step183834 : Forces 14 118 17 [1,6,8,0,4,12,10,9,11,13,0,3,2] [] Required := by
  refine splitGap ?_ step185874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185875⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185876⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178628 : Forces 14 118 16 [1,6,8,0,4,12,10,9,11,13,0,3,2] [] Required := by
  refine advance 4 6 ?_ step183834
  decide +kernel

theorem step169647 : Forces 14 118 15 [1,6,8,0,4,12,10,9,11,13,0,3,2] [] Required := by
  refine advance 0 3 ?_ step178628
  decide +kernel

theorem step152669 : Forces 14 118 14 [1,6,8,0,4,12,10,9,11,13,0,3,2] [] Required := by
  refine advance 1 3 ?_ step169647
  decide +kernel

theorem step152670 : Forces 14 118 14 [1,6,8,0,4,12,10,9,11,0,13,3,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step118068 : Forces 14 118 13 [1,6,8,0,4,12,10,9,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step152667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152668⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152669⟩, step152670⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152671 : Forces 14 118 14 [1,6,8,0,4,0,10,9,11,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step152672 : Forces 14 118 14 [1,6,8,13,4,0,10,9,11,12,0,3,2] [] Required := by
  refine collision 0 5 7 10 32 ?_
  decide +kernel

theorem step152673 : Forces 14 118 14 [1,6,8,0,4,13,10,9,11,12,0,3,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step152674 : Forces 14 118 14 [1,6,8,0,4,0,10,9,11,12,13,3,2] [] Required := by
  refine collision 6 9 9 13 30 ?_
  decide +kernel

theorem step118069 : Forces 14 118 13 [1,6,8,0,4,0,10,9,11,12,0,3,2] [] Required := by
  refine splitGap ?_ step152671 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152672⟩, True.intro⟩, step152673⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152674⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118070 : Forces 14 118 13 [1,6,8,0,4,0,10,9,11,0,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step71325 : Forces 14 118 12 [1,6,8,0,4,0,10,9,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step118066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118067⟩, True.intro⟩, step118068⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118069⟩, step118070⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118071 : Forces 14 118 13 [1,6,8,0,4,0,10,9,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step118072 : Forces 14 118 13 [1,6,8,12,4,0,10,9,0,11,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c99062873103186),(2,p 0x366ad454a4a04a4e4473143188),(2,p 0x1ab59325281e318a)] ?_
  decide +kernel

theorem step152675 : Forces 14 118 14 [1,6,8,0,4,12,10,9,0,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step152676 : Forces 14 118 14 [1,6,8,13,4,12,10,9,0,11,0,3,2] [] Required := by
  refine collision 1 5 5 8 31 ?_
  decide +kernel

theorem step152677 : Forces 14 118 14 [1,6,8,0,4,12,10,9,13,11,0,3,2] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step152678 : Forces 14 118 14 [1,6,8,0,4,12,10,9,0,11,13,3,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step118073 : Forces 14 118 13 [1,6,8,0,4,12,10,9,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step152675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152676⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152677⟩, True.intro⟩, step152678⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152679 : Forces 14 118 14 [1,6,8,0,4,0,10,9,12,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step152680 : Forces 14 118 14 [1,6,8,13,4,0,10,9,12,11,0,3,2] [] Required := by
  refine collision 0 5 7 10 32 ?_
  decide +kernel

theorem step152681 : Forces 14 118 14 [1,6,8,0,4,13,10,9,12,11,0,3,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step185877 : Forces 14 118 18 [1,6,8,0,4,0,10,9,12,11,13,3,2] [17] Required := by
  refine priced 58 [(4,p 0x4c831478c41852082902),(2,p 0x44731468841842082102),(2,p 0x3c63142108)] ?_
  decide +kernel

theorem step185878 : Forces 14 118 18 [1,6,8,17,4,0,10,9,12,11,13,3,2] [] Required := by
  refine collision 2 5 9 13 29 ?_
  decide +kernel

theorem step185879 : Forces 14 118 18 [1,6,8,0,4,17,10,9,12,11,13,3,2] [] Required := by
  refine collision 5 7 9 12 27 ?_
  decide +kernel

theorem step183835 : Forces 14 118 17 [1,6,8,0,4,0,10,9,12,11,13,3,2] [] Required := by
  refine splitGap ?_ step185877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185878⟩, True.intro⟩, step185879⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178629 : Forces 14 118 16 [1,6,8,0,4,0,10,9,12,11,13,3,2] [] Required := by
  refine advance 10 12 ?_ step183835
  decide +kernel

theorem step169648 : Forces 14 118 15 [1,6,8,0,4,0,10,9,12,11,13,3,2] [] Required := by
  refine advance 0 3 ?_ step178629
  decide +kernel

theorem step152682 : Forces 14 118 14 [1,6,8,0,4,0,10,9,12,11,13,3,2] [] Required := by
  refine advance 1 3 ?_ step169648
  decide +kernel

theorem step118074 : Forces 14 118 13 [1,6,8,0,4,0,10,9,12,11,0,3,2] [] Required := by
  refine splitGap ?_ step152679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152680⟩, True.intro⟩, step152681⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152682⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118075 : Forces 14 118 13 [1,6,8,0,4,0,10,9,0,11,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step71326 : Forces 14 118 12 [1,6,8,0,4,0,10,9,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step118071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118072⟩, True.intro⟩, step118073⟩, True.intro⟩, True.intro⟩, step118074⟩, True.intro⟩, step118075⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71327 : Forces 14 118 12 [1,6,8,0,4,0,10,9,0,0,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step37832 : Forces 14 118 11 [1,6,8,0,4,0,10,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step71322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step71323⟩, True.intro⟩, step71324⟩, True.intro⟩, True.intro⟩, step71325⟩, step71326⟩, step71327⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71328 : Forces 14 118 12 [1,6,8,0,4,0,0,9,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c831478c41852082902),(2,p 0x6db294914a41344731468841842082102),(2,p 0xd94a5113c63142108)] ?_
  decide +kernel

theorem step71329 : Forces 14 118 12 [1,6,8,11,4,0,0,9,10,0,0,3,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step71330 : Forces 14 118 12 [1,6,8,0,4,11,0,9,10,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step118076 : Forces 14 118 13 [1,6,8,0,4,0,11,9,10,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step118077 : Forces 14 118 13 [1,6,8,12,4,0,11,9,10,0,0,3,2] [] Required := by
  refine collision 1 5 6 9 30 ?_
  decide +kernel

theorem step152683 : Forces 14 118 14 [1,6,8,0,4,12,11,9,10,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c78c41852082902),(2,p 0x36d94a48a52068841842082102),(2,p 0x6ca5282108)] ?_
  decide +kernel

theorem step152684 : Forces 14 118 14 [1,6,8,13,4,12,11,9,10,0,0,3,2] [] Required := by
  refine collision 0 5 5 8 32 ?_
  decide +kernel

theorem step152685 : Forces 14 118 14 [1,6,8,0,4,12,11,9,10,13,0,3,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step152686 : Forces 14 118 14 [1,6,8,0,4,12,11,9,10,0,13,3,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step118078 : Forces 14 118 13 [1,6,8,0,4,12,11,9,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step152683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152684⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152685⟩, step152686⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152687 : Forces 14 118 14 [1,6,8,0,4,0,11,9,10,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step152688 : Forces 14 118 14 [1,6,8,13,4,0,11,9,10,12,0,3,2] [] Required := by
  refine collision 1 5 7 10 31 ?_
  decide +kernel

theorem step183836 : Forces 14 118 17 [1,6,8,0,4,13,11,9,10,12,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step183837 : Forces 14 118 17 [1,6,8,16,4,13,11,9,10,12,0,3,2] [] Required := by
  refine collision 0 4 7 10 31 ?_
  decide +kernel

theorem step183838 : Forces 14 118 17 [1,6,8,0,4,13,11,9,10,12,16,3,2] [] Required := by
  refine collision 7 9 10 12 19 ?_
  decide +kernel

theorem step178630 : Forces 14 118 16 [1,6,8,0,4,13,11,9,10,12,0,3,2] [] Required := by
  refine splitGap ?_ step183836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183837⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183838⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169649 : Forces 14 118 15 [1,6,8,0,4,13,11,9,10,12,0,3,2] [] Required := by
  refine advance 0 3 ?_ step178630
  decide +kernel

theorem step152689 : Forces 14 118 14 [1,6,8,0,4,13,11,9,10,12,0,3,2] [] Required := by
  refine advance 1 3 ?_ step169649
  decide +kernel

theorem step152690 : Forces 14 118 14 [1,6,8,0,4,0,11,9,10,12,13,3,2] [] Required := by
  refine collision 6 9 9 13 30 ?_
  decide +kernel

theorem step118079 : Forces 14 118 13 [1,6,8,0,4,0,11,9,10,12,0,3,2] [] Required := by
  refine splitGap ?_ step152687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152688⟩, True.intro⟩, step152689⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152690⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118080 : Forces 14 118 13 [1,6,8,0,4,0,11,9,10,0,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step71331 : Forces 14 118 12 [1,6,8,0,4,0,11,9,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step118076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118077⟩, True.intro⟩, step118078⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118079⟩, step118080⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118081 : Forces 14 118 13 [1,6,8,0,4,0,0,9,10,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4154c831478c41852082902),(2,p 0xd9ab51344731468841842082102),(2,p 0x1ab5913c63142108)] ?_
  decide +kernel

theorem step118082 : Forces 14 118 13 [1,6,8,12,4,0,0,9,10,11,0,3,2] [] Required := by
  refine collision 1 5 7 10 30 ?_
  decide +kernel

theorem step152691 : Forces 14 118 14 [1,6,8,0,4,12,0,9,10,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step152692 : Forces 14 118 14 [1,6,8,13,4,12,0,9,10,11,0,3,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step185880 : Forces 14 118 18 [1,6,8,0,4,12,13,9,10,11,0,3,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185881 : Forces 14 118 18 [1,6,8,17,4,12,13,9,10,11,0,3,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step185882 : Forces 14 118 18 [1,6,8,0,4,12,13,9,10,11,17,3,2] [] Required := by
  refine collision 6 8 10 13 22 ?_
  decide +kernel

theorem step183839 : Forces 14 118 17 [1,6,8,0,4,12,13,9,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step185880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185881⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185882⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178631 : Forces 14 118 16 [1,6,8,0,4,12,13,9,10,11,0,3,2] [] Required := by
  refine advance 4 6 ?_ step183839
  decide +kernel

theorem step169650 : Forces 14 118 15 [1,6,8,0,4,12,13,9,10,11,0,3,2] [] Required := by
  refine advance 0 3 ?_ step178631
  decide +kernel

theorem step152693 : Forces 14 118 14 [1,6,8,0,4,12,13,9,10,11,0,3,2] [] Required := by
  refine advance 1 3 ?_ step169650
  decide +kernel

theorem step152694 : Forces 14 118 14 [1,6,8,0,4,12,0,9,10,11,13,3,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step118083 : Forces 14 118 13 [1,6,8,0,4,12,0,9,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step152691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152692⟩, True.intro⟩, True.intro⟩, step152693⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152694⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118084 : Forces 14 118 13 [1,6,8,0,4,0,12,9,10,11,0,3,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step118085 : Forces 14 118 13 [1,6,8,0,4,0,0,9,10,11,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step71332 : Forces 14 118 12 [1,6,8,0,4,0,0,9,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step118081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118082⟩, True.intro⟩, step118083⟩, step118084⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118085⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71333 : Forces 14 118 12 [1,6,8,0,4,0,0,9,10,0,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step37833 : Forces 14 118 11 [1,6,8,0,4,0,0,9,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step71328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step71329⟩, True.intro⟩, step71330⟩, step71331⟩, True.intro⟩, True.intro⟩, step71332⟩, step71333⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71334 : Forces 14 118 12 [1,6,8,0,4,0,0,9,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step71335 : Forces 14 118 12 [1,6,8,11,4,0,0,9,0,10,0,3,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step71336 : Forces 14 118 12 [1,6,8,0,4,11,0,9,0,10,0,3,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step118086 : Forces 14 118 13 [1,6,8,0,4,0,11,9,0,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step118087 : Forces 14 118 13 [1,6,8,12,4,0,11,9,0,10,0,3,2] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step152695 : Forces 14 118 14 [1,6,8,0,4,12,11,9,0,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step152696 : Forces 14 118 14 [1,6,8,13,4,12,11,9,0,10,0,3,2] [] Required := by
  refine collision 0 5 5 8 32 ?_
  decide +kernel

theorem step152697 : Forces 14 118 14 [1,6,8,0,4,12,11,9,13,10,0,3,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step152698 : Forces 14 118 14 [1,6,8,0,4,12,11,9,0,10,13,3,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step118088 : Forces 14 118 13 [1,6,8,0,4,12,11,9,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step152695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152696⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152697⟩, True.intro⟩, step152698⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152699 : Forces 14 118 14 [1,6,8,0,4,0,11,9,12,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step152700 : Forces 14 118 14 [1,6,8,13,4,0,11,9,12,10,0,3,2] [] Required := by
  refine collision 1 5 7 10 31 ?_
  decide +kernel

theorem step183840 : Forces 14 118 17 [1,6,8,0,4,13,11,9,12,10,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step183841 : Forces 14 118 17 [1,6,8,16,4,13,11,9,12,10,0,3,2] [] Required := by
  refine collision 0 4 7 10 31 ?_
  decide +kernel

theorem step183842 : Forces 14 118 17 [1,6,8,0,4,13,11,9,12,10,16,3,2] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step178632 : Forces 14 118 16 [1,6,8,0,4,13,11,9,12,10,0,3,2] [] Required := by
  refine splitGap ?_ step183840 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183841⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183842⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169651 : Forces 14 118 15 [1,6,8,0,4,13,11,9,12,10,0,3,2] [] Required := by
  refine advance 0 3 ?_ step178632
  decide +kernel

theorem step152701 : Forces 14 118 14 [1,6,8,0,4,13,11,9,12,10,0,3,2] [] Required := by
  refine advance 1 3 ?_ step169651
  decide +kernel

theorem step152702 : Forces 14 118 14 [1,6,8,0,4,0,11,9,12,10,13,3,2] [] Required := by
  refine priced 2 [(1,p 0x3463142908)] ?_
  decide +kernel

theorem step118089 : Forces 14 118 13 [1,6,8,0,4,0,11,9,12,10,0,3,2] [] Required := by
  refine splitGap ?_ step152699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152700⟩, True.intro⟩, step152701⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152702⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118090 : Forces 14 118 13 [1,6,8,0,4,0,11,9,0,10,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step71337 : Forces 14 118 12 [1,6,8,0,4,0,11,9,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step118086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118087⟩, True.intro⟩, step118088⟩, True.intro⟩, True.intro⟩, step118089⟩, True.intro⟩, step118090⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118091 : Forces 14 118 13 [1,6,8,0,4,0,0,9,11,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4154c831478c41852082902),(2,p 0xd9ab51344731468841842082102),(2,p 0x1ab5913c63142108)] ?_
  decide +kernel

theorem step118092 : Forces 14 118 13 [1,6,8,12,4,0,0,9,11,10,0,3,2] [] Required := by
  refine collision 1 5 7 10 30 ?_
  decide +kernel

theorem step152703 : Forces 14 118 14 [1,6,8,0,4,12,0,9,11,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step152704 : Forces 14 118 14 [1,6,8,13,4,12,0,9,11,10,0,3,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step185883 : Forces 14 118 18 [1,6,8,0,4,12,13,9,11,10,0,3,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185884 : Forces 14 118 18 [1,6,8,17,4,12,13,9,11,10,0,3,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step185885 : Forces 14 118 18 [1,6,8,0,4,12,13,9,11,10,17,3,2] [] Required := by
  refine collision 6 8 10 13 22 ?_
  decide +kernel

theorem step183843 : Forces 14 118 17 [1,6,8,0,4,12,13,9,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step185883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185884⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185885⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178633 : Forces 14 118 16 [1,6,8,0,4,12,13,9,11,10,0,3,2] [] Required := by
  refine advance 4 6 ?_ step183843
  decide +kernel

theorem step169652 : Forces 14 118 15 [1,6,8,0,4,12,13,9,11,10,0,3,2] [] Required := by
  refine advance 0 3 ?_ step178633
  decide +kernel

theorem step152705 : Forces 14 118 14 [1,6,8,0,4,12,13,9,11,10,0,3,2] [] Required := by
  refine advance 1 3 ?_ step169652
  decide +kernel

theorem step152706 : Forces 14 118 14 [1,6,8,0,4,12,0,9,11,10,13,3,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step118093 : Forces 14 118 13 [1,6,8,0,4,12,0,9,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step152703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152704⟩, True.intro⟩, True.intro⟩, step152705⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152706⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118094 : Forces 14 118 13 [1,6,8,0,4,0,12,9,11,10,0,3,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step118095 : Forces 14 118 13 [1,6,8,0,4,0,0,9,11,10,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step71338 : Forces 14 118 12 [1,6,8,0,4,0,0,9,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step118091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118092⟩, True.intro⟩, step118093⟩, step118094⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118095⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71339 : Forces 14 118 12 [1,6,8,0,4,0,0,9,0,10,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step37834 : Forces 14 118 11 [1,6,8,0,4,0,0,9,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step71334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step71335⟩, True.intro⟩, step71336⟩, step71337⟩, True.intro⟩, step71338⟩, True.intro⟩, step71339⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37835 : Forces 14 118 11 [1,6,8,0,4,0,0,9,0,0,10,3,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step20391 : Forces 14 118 10 [1,6,8,0,4,0,0,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step37829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step37830⟩, True.intro⟩, step37831⟩, step37832⟩, True.intro⟩, step37833⟩, step37834⟩, step37835⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37836 : Forces 14 118 11 [1,6,8,0,4,0,0,0,9,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d54c831478c41852082902),(2,p 0xdb6529255344731468841842082102),(2,p 0x3652944d13c63142108)] ?_
  decide +kernel

theorem step37837 : Forces 14 118 11 [1,6,8,10,4,0,0,0,9,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step37838 : Forces 14 118 11 [1,6,8,0,4,10,0,0,9,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step71340 : Forces 14 118 12 [1,6,8,0,4,0,10,0,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step71341 : Forces 14 118 12 [1,6,8,11,4,0,10,0,9,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step71342 : Forces 14 118 12 [1,6,8,0,4,11,10,0,9,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step118096 : Forces 14 118 13 [1,6,8,0,4,0,10,11,9,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step118097 : Forces 14 118 13 [1,6,8,12,4,0,10,11,9,0,0,3,2] [] Required := by
  refine collision 2 4 7 9 20 ?_
  decide +kernel

theorem step152707 : Forces 14 118 14 [1,6,8,0,4,12,10,11,9,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c78c41852082902),(2,p 0x36d94a48a52068841842082102),(2,p 0x6ca5282108)] ?_
  decide +kernel

theorem step152708 : Forces 14 118 14 [1,6,8,13,4,12,10,11,9,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step152709 : Forces 14 118 14 [1,6,8,0,4,12,10,11,9,13,0,3,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step152710 : Forces 14 118 14 [1,6,8,0,4,12,10,11,9,0,13,3,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step118098 : Forces 14 118 13 [1,6,8,0,4,12,10,11,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step152707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152708⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152709⟩, step152710⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118099 : Forces 14 118 13 [1,6,8,0,4,0,10,11,9,12,0,3,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step118100 : Forces 14 118 13 [1,6,8,0,4,0,10,11,9,0,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step71343 : Forces 14 118 12 [1,6,8,0,4,0,10,11,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step118096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118097⟩, True.intro⟩, step118098⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118099⟩, step118100⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118101 : Forces 14 118 13 [1,6,8,0,4,0,10,0,9,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step118102 : Forces 14 118 13 [1,6,8,12,4,0,10,0,9,11,0,3,2] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step152711 : Forces 14 118 14 [1,6,8,0,4,12,10,0,9,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step152712 : Forces 14 118 14 [1,6,8,13,4,12,10,0,9,11,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step152713 : Forces 14 118 14 [1,6,8,0,4,12,10,13,9,11,0,3,2] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step152714 : Forces 14 118 14 [1,6,8,0,4,12,10,0,9,11,13,3,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step118103 : Forces 14 118 13 [1,6,8,0,4,12,10,0,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step152711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152712⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152713⟩, True.intro⟩, True.intro⟩, step152714⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152715 : Forces 14 118 14 [1,6,8,0,4,0,10,12,9,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step152716 : Forces 14 118 14 [1,6,8,13,4,0,10,12,9,11,0,3,2] [] Required := by
  refine collision 0 5 7 10 32 ?_
  decide +kernel

theorem step183844 : Forces 14 118 17 [1,6,8,0,4,13,10,12,9,11,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step183845 : Forces 14 118 17 [1,6,8,16,4,13,10,12,9,11,0,3,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step183846 : Forces 14 118 17 [1,6,8,0,4,13,10,12,9,11,16,3,2] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step178634 : Forces 14 118 16 [1,6,8,0,4,13,10,12,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step183844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183845⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183846⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169653 : Forces 14 118 15 [1,6,8,0,4,13,10,12,9,11,0,3,2] [] Required := by
  refine advance 0 3 ?_ step178634
  decide +kernel

theorem step152717 : Forces 14 118 14 [1,6,8,0,4,13,10,12,9,11,0,3,2] [] Required := by
  refine advance 1 3 ?_ step169653
  decide +kernel

theorem step152718 : Forces 14 118 14 [1,6,8,0,4,0,10,12,9,11,13,3,2] [] Required := by
  refine priced 9 [(1,p 0x44831468a41852082902),(2,p 0x318c)] ?_
  decide +kernel

theorem step118104 : Forces 14 118 13 [1,6,8,0,4,0,10,12,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step152715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152716⟩, True.intro⟩, step152717⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152718⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118105 : Forces 14 118 13 [1,6,8,0,4,0,10,0,9,11,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step71344 : Forces 14 118 12 [1,6,8,0,4,0,10,0,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step118101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118102⟩, True.intro⟩, step118103⟩, True.intro⟩, step118104⟩, True.intro⟩, True.intro⟩, step118105⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71345 : Forces 14 118 12 [1,6,8,0,4,0,10,0,9,0,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step37839 : Forces 14 118 11 [1,6,8,0,4,0,10,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step71340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step71341⟩, True.intro⟩, step71342⟩, True.intro⟩, step71343⟩, True.intro⟩, step71344⟩, step71345⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71346 : Forces 14 118 12 [1,6,8,0,4,0,0,10,9,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c831478c41852082902),(2,p 0x6db294914a41344731468841842082102),(2,p 0xd94a5113c63142108)] ?_
  decide +kernel

theorem step71347 : Forces 14 118 12 [1,6,8,11,4,0,0,10,9,0,0,3,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step71348 : Forces 14 118 12 [1,6,8,0,4,11,0,10,9,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step118106 : Forces 14 118 13 [1,6,8,0,4,0,11,10,9,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step118107 : Forces 14 118 13 [1,6,8,12,4,0,11,10,9,0,0,3,2] [] Required := by
  refine collision 1 5 6 9 30 ?_
  decide +kernel

theorem step152719 : Forces 14 118 14 [1,6,8,0,4,12,11,10,9,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c78c41852082902),(2,p 0x36d94a48a52068841842082102),(2,p 0x6ca5282108)] ?_
  decide +kernel

theorem step152720 : Forces 14 118 14 [1,6,8,13,4,12,11,10,9,0,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step185886 : Forces 14 118 18 [1,6,8,0,4,12,11,10,9,13,0,3,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185887 : Forces 14 118 18 [1,6,8,17,4,12,11,10,9,13,0,3,2] [] Required := by
  refine collision 0 4 7 10 32 ?_
  decide +kernel

theorem step185888 : Forces 14 118 18 [1,6,8,0,4,12,11,10,9,13,17,3,2] [] Required := by
  refine collision 8 10 10 13 22 ?_
  decide +kernel

theorem step183847 : Forces 14 118 17 [1,6,8,0,4,12,11,10,9,13,0,3,2] [] Required := by
  refine splitGap ?_ step185886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185887⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185888⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178635 : Forces 14 118 16 [1,6,8,0,4,12,11,10,9,13,0,3,2] [] Required := by
  refine advance 4 6 ?_ step183847
  decide +kernel

theorem step169654 : Forces 14 118 15 [1,6,8,0,4,12,11,10,9,13,0,3,2] [] Required := by
  refine advance 0 3 ?_ step178635
  decide +kernel

theorem step152721 : Forces 14 118 14 [1,6,8,0,4,12,11,10,9,13,0,3,2] [] Required := by
  refine advance 1 3 ?_ step169654
  decide +kernel

theorem step152722 : Forces 14 118 14 [1,6,8,0,4,12,11,10,9,0,13,3,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step118108 : Forces 14 118 13 [1,6,8,0,4,12,11,10,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step152719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152720⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152721⟩, step152722⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118109 : Forces 14 118 13 [1,6,8,0,4,0,11,10,9,12,0,3,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step118110 : Forces 14 118 13 [1,6,8,0,4,0,11,10,9,0,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step71349 : Forces 14 118 12 [1,6,8,0,4,0,11,10,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step118106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118107⟩, True.intro⟩, step118108⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118109⟩, step118110⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118111 : Forces 14 118 13 [1,6,8,0,4,0,0,10,9,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4154c831478c41852082902),(2,p 0xd9ab51344731468841842082102),(2,p 0x1ab5913c63142108)] ?_
  decide +kernel

theorem step118112 : Forces 14 118 13 [1,6,8,12,4,0,0,10,9,11,0,3,2] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step152723 : Forces 14 118 14 [1,6,8,0,4,12,0,10,9,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step152724 : Forces 14 118 14 [1,6,8,13,4,12,0,10,9,11,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839439c8),(2,p 0x366ad44c839839ca),(2,p 0x356b2239cc)] ?_
  decide +kernel

theorem step185889 : Forces 14 118 18 [1,6,8,0,4,12,13,10,9,11,0,3,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185890 : Forces 14 118 18 [1,6,8,17,4,12,13,10,9,11,0,3,2] [] Required := by
  refine collision 0 4 6 9 32 ?_
  decide +kernel

theorem step185891 : Forces 14 118 18 [1,6,8,0,4,12,13,10,9,11,17,3,2] [] Required := by
  refine collision 8 10 10 12 20 ?_
  decide +kernel

theorem step183848 : Forces 14 118 17 [1,6,8,0,4,12,13,10,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step185889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185890⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185891⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178636 : Forces 14 118 16 [1,6,8,0,4,12,13,10,9,11,0,3,2] [] Required := by
  refine advance 4 6 ?_ step183848
  decide +kernel

theorem step169655 : Forces 14 118 15 [1,6,8,0,4,12,13,10,9,11,0,3,2] [] Required := by
  refine advance 0 3 ?_ step178636
  decide +kernel

theorem step152725 : Forces 14 118 14 [1,6,8,0,4,12,13,10,9,11,0,3,2] [] Required := by
  refine advance 1 3 ?_ step169655
  decide +kernel

theorem step152726 : Forces 14 118 14 [1,6,8,0,4,12,0,10,9,11,13,3,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step118113 : Forces 14 118 13 [1,6,8,0,4,12,0,10,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step152723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152724⟩, True.intro⟩, True.intro⟩, step152725⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152726⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152727 : Forces 14 118 14 [1,6,8,0,4,0,12,10,9,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step152728 : Forces 14 118 14 [1,6,8,13,4,0,12,10,9,11,0,3,2] [] Required := by
  refine collision 1 5 6 9 31 ?_
  decide +kernel

theorem step183849 : Forces 14 118 17 [1,6,8,0,4,13,12,10,9,11,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step183850 : Forces 14 118 17 [1,6,8,16,4,13,12,10,9,11,0,3,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step183851 : Forces 14 118 17 [1,6,8,0,4,13,12,10,9,11,16,3,2] [] Required := by
  refine collision 7 9 10 12 19 ?_
  decide +kernel

theorem step178637 : Forces 14 118 16 [1,6,8,0,4,13,12,10,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step183849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183850⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183851⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169656 : Forces 14 118 15 [1,6,8,0,4,13,12,10,9,11,0,3,2] [] Required := by
  refine advance 0 3 ?_ step178637
  decide +kernel

theorem step152729 : Forces 14 118 14 [1,6,8,0,4,13,12,10,9,11,0,3,2] [] Required := by
  refine advance 1 3 ?_ step169656
  decide +kernel

theorem step152730 : Forces 14 118 14 [1,6,8,0,4,0,12,10,9,11,13,3,2] [] Required := by
  refine priced 9 [(1,p 0x44831468a41852082902),(2,p 0x318c)] ?_
  decide +kernel

theorem step118114 : Forces 14 118 13 [1,6,8,0,4,0,12,10,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step152727 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152728⟩, True.intro⟩, step152729⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152730⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118115 : Forces 14 118 13 [1,6,8,0,4,0,0,10,9,11,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step71350 : Forces 14 118 12 [1,6,8,0,4,0,0,10,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step118111 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118112⟩, True.intro⟩, step118113⟩, step118114⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118115⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71351 : Forces 14 118 12 [1,6,8,0,4,0,0,10,9,0,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step37840 : Forces 14 118 11 [1,6,8,0,4,0,0,10,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step71346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step71347⟩, True.intro⟩, step71348⟩, step71349⟩, True.intro⟩, True.intro⟩, step71350⟩, step71351⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71352 : Forces 14 118 12 [1,6,8,0,4,0,0,0,9,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d54c831478c41852082902),(2,p 0x366ad455344731468841842082102),(2,p 0x6ad64d13c63142108)] ?_
  decide +kernel

theorem step71353 : Forces 14 118 12 [1,6,8,11,4,0,0,0,9,10,0,3,2] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step71354 : Forces 14 118 12 [1,6,8,0,4,11,0,0,9,10,0,3,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step118116 : Forces 14 118 13 [1,6,8,0,4,0,11,0,9,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step118117 : Forces 14 118 13 [1,6,8,12,4,0,11,0,9,10,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c99062873103186),(2,p 0x1b356a2a4a0e4473143188),(2,p 0x1ab59321071e318a)] ?_
  decide +kernel

theorem step152731 : Forces 14 118 14 [1,6,8,0,4,12,11,0,9,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step152732 : Forces 14 118 14 [1,6,8,13,4,12,11,0,9,10,0,3,2] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step185892 : Forces 14 118 18 [1,6,8,0,4,12,11,13,9,10,0,3,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185893 : Forces 14 118 18 [1,6,8,17,4,12,11,13,9,10,0,3,2] [] Required := by
  refine collision 0 4 7 10 32 ?_
  decide +kernel

theorem step185894 : Forces 14 118 18 [1,6,8,0,4,12,11,13,9,10,17,3,2] [] Required := by
  refine collision 7 9 10 13 22 ?_
  decide +kernel

theorem step183852 : Forces 14 118 17 [1,6,8,0,4,12,11,13,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step185892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185893⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185894⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178638 : Forces 14 118 16 [1,6,8,0,4,12,11,13,9,10,0,3,2] [] Required := by
  refine advance 4 6 ?_ step183852
  decide +kernel

theorem step169657 : Forces 14 118 15 [1,6,8,0,4,12,11,13,9,10,0,3,2] [] Required := by
  refine advance 0 3 ?_ step178638
  decide +kernel

theorem step152733 : Forces 14 118 14 [1,6,8,0,4,12,11,13,9,10,0,3,2] [] Required := by
  refine advance 1 3 ?_ step169657
  decide +kernel

theorem step152734 : Forces 14 118 14 [1,6,8,0,4,12,11,0,9,10,13,3,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step118118 : Forces 14 118 13 [1,6,8,0,4,12,11,0,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step152731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152732⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152733⟩, True.intro⟩, True.intro⟩, step152734⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152735 : Forces 14 118 14 [1,6,8,0,4,0,11,12,9,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step152736 : Forces 14 118 14 [1,6,8,13,4,0,11,12,9,10,0,3,2] [] Required := by
  refine collision 1 5 7 10 31 ?_
  decide +kernel

theorem step183853 : Forces 14 118 17 [1,6,8,0,4,13,11,12,9,10,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step183854 : Forces 14 118 17 [1,6,8,16,4,13,11,12,9,10,0,3,2] [] Required := by
  refine collision 0 4 7 10 31 ?_
  decide +kernel

theorem step183855 : Forces 14 118 17 [1,6,8,0,4,13,11,12,9,10,16,3,2] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step178639 : Forces 14 118 16 [1,6,8,0,4,13,11,12,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step183853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183854⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183855⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169658 : Forces 14 118 15 [1,6,8,0,4,13,11,12,9,10,0,3,2] [] Required := by
  refine advance 0 3 ?_ step178639
  decide +kernel

theorem step152737 : Forces 14 118 14 [1,6,8,0,4,13,11,12,9,10,0,3,2] [] Required := by
  refine advance 1 3 ?_ step169658
  decide +kernel

theorem step152738 : Forces 14 118 14 [1,6,8,0,4,0,11,12,9,10,13,3,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step118119 : Forces 14 118 13 [1,6,8,0,4,0,11,12,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step152735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152736⟩, True.intro⟩, step152737⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152738⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118120 : Forces 14 118 13 [1,6,8,0,4,0,11,0,9,10,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step71355 : Forces 14 118 12 [1,6,8,0,4,0,11,0,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step118116 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118117⟩, True.intro⟩, step118118⟩, True.intro⟩, step118119⟩, True.intro⟩, True.intro⟩, step118120⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118121 : Forces 14 118 13 [1,6,8,0,4,0,0,11,9,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4154c831478c41852082902),(2,p 0xd9ab51344731468841842082102),(2,p 0x1ab5913c63142108)] ?_
  decide +kernel

theorem step118122 : Forces 14 118 13 [1,6,8,12,4,0,0,11,9,10,0,3,2] [] Required := by
  refine collision 1 5 7 10 30 ?_
  decide +kernel

theorem step152739 : Forces 14 118 14 [1,6,8,0,4,12,0,11,9,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step152740 : Forces 14 118 14 [1,6,8,13,4,12,0,11,9,10,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839439c8),(2,p 0x366ad44c839839ca),(2,p 0x356b2239cc)] ?_
  decide +kernel

theorem step185895 : Forces 14 118 18 [1,6,8,0,4,12,13,11,9,10,0,3,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185896 : Forces 14 118 18 [1,6,8,17,4,12,13,11,9,10,0,3,2] [] Required := by
  refine collision 3 6 6 9 33 ?_
  decide +kernel

theorem step185897 : Forces 14 118 18 [1,6,8,0,4,12,13,11,9,10,17,3,2] [] Required := by
  refine collision 7 9 10 12 20 ?_
  decide +kernel

theorem step183856 : Forces 14 118 17 [1,6,8,0,4,12,13,11,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step185895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185896⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185897⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178640 : Forces 14 118 16 [1,6,8,0,4,12,13,11,9,10,0,3,2] [] Required := by
  refine advance 4 6 ?_ step183856
  decide +kernel

theorem step169659 : Forces 14 118 15 [1,6,8,0,4,12,13,11,9,10,0,3,2] [] Required := by
  refine advance 0 3 ?_ step178640
  decide +kernel

theorem step152741 : Forces 14 118 14 [1,6,8,0,4,12,13,11,9,10,0,3,2] [] Required := by
  refine advance 1 3 ?_ step169659
  decide +kernel

theorem step152742 : Forces 14 118 14 [1,6,8,0,4,12,0,11,9,10,13,3,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step118123 : Forces 14 118 13 [1,6,8,0,4,12,0,11,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step152739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152740⟩, True.intro⟩, True.intro⟩, step152741⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152742⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152743 : Forces 14 118 14 [1,6,8,0,4,0,12,11,9,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step152744 : Forces 14 118 14 [1,6,8,13,4,0,12,11,9,10,0,3,2] [] Required := by
  refine collision 0 5 6 9 32 ?_
  decide +kernel

theorem step183857 : Forces 14 118 17 [1,6,8,0,4,13,12,11,9,10,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step183858 : Forces 14 118 17 [1,6,8,16,4,13,12,11,9,10,0,3,2] [] Required := by
  refine collision 1 4 7 10 30 ?_
  decide +kernel

theorem step183859 : Forces 14 118 17 [1,6,8,0,4,13,12,11,9,10,16,3,2] [] Required := by
  refine collision 8 10 10 12 19 ?_
  decide +kernel

theorem step178641 : Forces 14 118 16 [1,6,8,0,4,13,12,11,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step183857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183858⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183859⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169660 : Forces 14 118 15 [1,6,8,0,4,13,12,11,9,10,0,3,2] [] Required := by
  refine advance 0 3 ?_ step178641
  decide +kernel

theorem step152745 : Forces 14 118 14 [1,6,8,0,4,13,12,11,9,10,0,3,2] [] Required := by
  refine advance 1 3 ?_ step169660
  decide +kernel

theorem step152746 : Forces 14 118 14 [1,6,8,0,4,0,12,11,9,10,13,3,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step118124 : Forces 14 118 13 [1,6,8,0,4,0,12,11,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step152743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152744⟩, True.intro⟩, step152745⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152746⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118125 : Forces 14 118 13 [1,6,8,0,4,0,0,11,9,10,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step71356 : Forces 14 118 12 [1,6,8,0,4,0,0,11,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step118121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118122⟩, True.intro⟩, step118123⟩, step118124⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118125⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71357 : Forces 14 118 12 [1,6,8,0,4,0,0,0,9,10,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step37841 : Forces 14 118 11 [1,6,8,0,4,0,0,0,9,10,0,3,2] [] Required := by
  refine splitGap ?_ step71352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step71353⟩, True.intro⟩, step71354⟩, step71355⟩, step71356⟩, True.intro⟩, True.intro⟩, step71357⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37842 : Forces 14 118 11 [1,6,8,0,4,0,0,0,9,0,10,3,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step20392 : Forces 14 118 10 [1,6,8,0,4,0,0,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step37836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step37837⟩, True.intro⟩, step37838⟩, step37839⟩, step37840⟩, True.intro⟩, step37841⟩, step37842⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37843 : Forces 14 118 11 [1,6,8,0,4,0,0,0,0,9,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d54c831478c41852082902),(2,p 0xd9ab51555344731468841842082102),(2,p 0x1ab5934d13c63142108)] ?_
  decide +kernel

theorem step37844 : Forces 14 118 11 [1,6,8,10,4,0,0,0,0,9,0,3,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step37845 : Forces 14 118 11 [1,6,8,0,4,10,0,0,0,9,0,3,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step71358 : Forces 14 118 12 [1,6,8,0,4,0,10,0,0,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step71359 : Forces 14 118 12 [1,6,8,11,4,0,10,0,0,9,0,3,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step71360 : Forces 14 118 12 [1,6,8,0,4,11,10,0,0,9,0,3,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step118126 : Forces 14 118 13 [1,6,8,0,4,0,10,11,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step118127 : Forces 14 118 13 [1,6,8,12,4,0,10,11,0,9,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c99062873103186),(2,p 0x366ad454a4a04a4e4473143188),(2,p 0x1ab59325281e318a)] ?_
  decide +kernel

theorem step152747 : Forces 14 118 14 [1,6,8,0,4,12,10,11,0,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step152748 : Forces 14 118 14 [1,6,8,13,4,12,10,11,0,9,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step152749 : Forces 14 118 14 [1,6,8,0,4,12,10,11,13,9,0,3,2] [] Required := by
  refine collision 5 7 8 10 22 ?_
  decide +kernel

theorem step152750 : Forces 14 118 14 [1,6,8,0,4,12,10,11,0,9,13,3,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step118128 : Forces 14 118 13 [1,6,8,0,4,12,10,11,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step152747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152748⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152749⟩, True.intro⟩, step152750⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118129 : Forces 14 118 13 [1,6,8,0,4,0,10,11,12,9,0,3,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step118130 : Forces 14 118 13 [1,6,8,0,4,0,10,11,0,9,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step71361 : Forces 14 118 12 [1,6,8,0,4,0,10,11,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step118126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118127⟩, True.intro⟩, step118128⟩, True.intro⟩, True.intro⟩, step118129⟩, True.intro⟩, step118130⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118131 : Forces 14 118 13 [1,6,8,0,4,0,10,0,11,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step118132 : Forces 14 118 13 [1,6,8,12,4,0,10,0,11,9,0,3,2] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step152751 : Forces 14 118 14 [1,6,8,0,4,12,10,0,11,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step152752 : Forces 14 118 14 [1,6,8,13,4,12,10,0,11,9,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step185898 : Forces 14 118 18 [1,6,8,0,4,12,10,13,11,9,0,3,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185899 : Forces 14 118 18 [1,6,8,17,4,12,10,13,11,9,0,3,2] [] Required := by
  refine collision 3 6 7 10 33 ?_
  decide +kernel

theorem step185900 : Forces 14 118 18 [1,6,8,0,4,12,10,13,11,9,17,3,2] [] Required := by
  refine collision 5 7 10 13 22 ?_
  decide +kernel

theorem step183860 : Forces 14 118 17 [1,6,8,0,4,12,10,13,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step185898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185899⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185900⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178642 : Forces 14 118 16 [1,6,8,0,4,12,10,13,11,9,0,3,2] [] Required := by
  refine advance 4 6 ?_ step183860
  decide +kernel

theorem step169661 : Forces 14 118 15 [1,6,8,0,4,12,10,13,11,9,0,3,2] [] Required := by
  refine advance 0 3 ?_ step178642
  decide +kernel

theorem step152753 : Forces 14 118 14 [1,6,8,0,4,12,10,13,11,9,0,3,2] [] Required := by
  refine advance 1 3 ?_ step169661
  decide +kernel

theorem step152754 : Forces 14 118 14 [1,6,8,0,4,12,10,0,11,9,13,3,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step118133 : Forces 14 118 13 [1,6,8,0,4,12,10,0,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step152751 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152752⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152753⟩, True.intro⟩, True.intro⟩, step152754⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152755 : Forces 14 118 14 [1,6,8,0,4,0,10,12,11,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step152756 : Forces 14 118 14 [1,6,8,13,4,0,10,12,11,9,0,3,2] [] Required := by
  refine collision 0 5 7 10 32 ?_
  decide +kernel

theorem step152757 : Forces 14 118 14 [1,6,8,0,4,13,10,12,11,9,0,3,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step152758 : Forces 14 118 14 [1,6,8,0,4,0,10,12,11,9,13,3,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step118134 : Forces 14 118 13 [1,6,8,0,4,0,10,12,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step152755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152756⟩, True.intro⟩, step152757⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152758⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118135 : Forces 14 118 13 [1,6,8,0,4,0,10,0,11,9,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step71362 : Forces 14 118 12 [1,6,8,0,4,0,10,0,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step118131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118132⟩, True.intro⟩, step118133⟩, True.intro⟩, step118134⟩, True.intro⟩, True.intro⟩, step118135⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71363 : Forces 14 118 12 [1,6,8,0,4,0,10,0,0,9,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step37846 : Forces 14 118 11 [1,6,8,0,4,0,10,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step71358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step71359⟩, True.intro⟩, step71360⟩, True.intro⟩, step71361⟩, step71362⟩, True.intro⟩, step71363⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71364 : Forces 14 118 12 [1,6,8,0,4,0,0,10,0,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step71365 : Forces 14 118 12 [1,6,8,11,4,0,0,10,0,9,0,3,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step71366 : Forces 14 118 12 [1,6,8,0,4,11,0,10,0,9,0,3,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step118136 : Forces 14 118 13 [1,6,8,0,4,0,11,10,0,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step118137 : Forces 14 118 13 [1,6,8,12,4,0,11,10,0,9,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c99062873103186),(2,p 0x366ad454a4a04a4e4473143188),(2,p 0x1ab59325281e318a)] ?_
  decide +kernel

theorem step152759 : Forces 14 118 14 [1,6,8,0,4,12,11,10,0,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step152760 : Forces 14 118 14 [1,6,8,13,4,12,11,10,0,9,0,3,2] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step152761 : Forces 14 118 14 [1,6,8,0,4,12,11,10,13,9,0,3,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step152762 : Forces 14 118 14 [1,6,8,0,4,12,11,10,0,9,13,3,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step118138 : Forces 14 118 13 [1,6,8,0,4,12,11,10,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step152759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152760⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152761⟩, True.intro⟩, step152762⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118139 : Forces 14 118 13 [1,6,8,0,4,0,11,10,12,9,0,3,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step118140 : Forces 14 118 13 [1,6,8,0,4,0,11,10,0,9,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step71367 : Forces 14 118 12 [1,6,8,0,4,0,11,10,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step118136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118137⟩, True.intro⟩, step118138⟩, True.intro⟩, True.intro⟩, step118139⟩, True.intro⟩, step118140⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118141 : Forces 14 118 13 [1,6,8,0,4,0,0,10,11,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4154c831478c41852082902),(2,p 0xd9ab51344731468841842082102),(2,p 0x1ab5913c63142108)] ?_
  decide +kernel

theorem step118142 : Forces 14 118 13 [1,6,8,12,4,0,0,10,11,9,0,3,2] [] Required := by
  refine collision 2 4 8 10 20 ?_
  decide +kernel

theorem step152763 : Forces 14 118 14 [1,6,8,0,4,12,0,10,11,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step152764 : Forces 14 118 14 [1,6,8,13,4,12,0,10,11,9,0,3,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step185901 : Forces 14 118 18 [1,6,8,0,4,12,13,10,11,9,0,3,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185902 : Forces 14 118 18 [1,6,8,17,4,12,13,10,11,9,0,3,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step185903 : Forces 14 118 18 [1,6,8,0,4,12,13,10,11,9,17,3,2] [] Required := by
  refine collision 8 10 10 12 20 ?_
  decide +kernel

theorem step183861 : Forces 14 118 17 [1,6,8,0,4,12,13,10,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step185901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185902⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185903⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178643 : Forces 14 118 16 [1,6,8,0,4,12,13,10,11,9,0,3,2] [] Required := by
  refine advance 4 6 ?_ step183861
  decide +kernel

theorem step169662 : Forces 14 118 15 [1,6,8,0,4,12,13,10,11,9,0,3,2] [] Required := by
  refine advance 0 3 ?_ step178643
  decide +kernel

theorem step152765 : Forces 14 118 14 [1,6,8,0,4,12,13,10,11,9,0,3,2] [] Required := by
  refine advance 1 3 ?_ step169662
  decide +kernel

theorem step152766 : Forces 14 118 14 [1,6,8,0,4,12,0,10,11,9,13,3,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step118143 : Forces 14 118 13 [1,6,8,0,4,12,0,10,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step152763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152764⟩, True.intro⟩, True.intro⟩, step152765⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152766⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152767 : Forces 14 118 14 [1,6,8,0,4,0,12,10,11,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step152768 : Forces 14 118 14 [1,6,8,13,4,0,12,10,11,9,0,3,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step183862 : Forces 14 118 17 [1,6,8,0,4,13,12,10,11,9,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step183863 : Forces 14 118 17 [1,6,8,16,4,13,12,10,11,9,0,3,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step183864 : Forces 14 118 17 [1,6,8,0,4,13,12,10,11,9,16,3,2] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step178644 : Forces 14 118 16 [1,6,8,0,4,13,12,10,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step183862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183863⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183864⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169663 : Forces 14 118 15 [1,6,8,0,4,13,12,10,11,9,0,3,2] [] Required := by
  refine advance 0 3 ?_ step178644
  decide +kernel

theorem step152769 : Forces 14 118 14 [1,6,8,0,4,13,12,10,11,9,0,3,2] [] Required := by
  refine advance 1 3 ?_ step169663
  decide +kernel

theorem step152770 : Forces 14 118 14 [1,6,8,0,4,0,12,10,11,9,13,3,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step118144 : Forces 14 118 13 [1,6,8,0,4,0,12,10,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step152767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152768⟩, True.intro⟩, step152769⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152770⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118145 : Forces 14 118 13 [1,6,8,0,4,0,0,10,11,9,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step71368 : Forces 14 118 12 [1,6,8,0,4,0,0,10,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step118141 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118142⟩, True.intro⟩, step118143⟩, step118144⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118145⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71369 : Forces 14 118 12 [1,6,8,0,4,0,0,10,0,9,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step37847 : Forces 14 118 11 [1,6,8,0,4,0,0,10,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step71364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step71365⟩, True.intro⟩, step71366⟩, step71367⟩, True.intro⟩, step71368⟩, True.intro⟩, step71369⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71370 : Forces 14 118 12 [1,6,8,0,4,0,0,0,10,9,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d54c831478c41852082902),(2,p 0x366ad455344731468841842082102),(2,p 0x6ad64d13c63142108)] ?_
  decide +kernel

theorem step71371 : Forces 14 118 12 [1,6,8,11,4,0,0,0,10,9,0,3,2] [] Required := by
  refine collision 2 4 8 10 19 ?_
  decide +kernel

theorem step71372 : Forces 14 118 12 [1,6,8,0,4,11,0,0,10,9,0,3,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step118146 : Forces 14 118 13 [1,6,8,0,4,0,11,0,10,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step118147 : Forces 14 118 13 [1,6,8,12,4,0,11,0,10,9,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c99062873103186),(2,p 0x1b356a2a4a0e4473143188),(2,p 0x1ab59321071e318a)] ?_
  decide +kernel

theorem step152771 : Forces 14 118 14 [1,6,8,0,4,12,11,0,10,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step152772 : Forces 14 118 14 [1,6,8,13,4,12,11,0,10,9,0,3,2] [] Required := by
  refine collision 1 4 4 7 27 ?_
  decide +kernel

theorem step152773 : Forces 14 118 14 [1,6,8,0,4,12,11,13,10,9,0,3,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step152774 : Forces 14 118 14 [1,6,8,0,4,12,11,0,10,9,13,3,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step118148 : Forces 14 118 13 [1,6,8,0,4,12,11,0,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step152771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152772⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152773⟩, True.intro⟩, True.intro⟩, step152774⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152775 : Forces 14 118 14 [1,6,8,0,4,0,11,12,10,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step152776 : Forces 14 118 14 [1,6,8,13,4,0,11,12,10,9,0,3,2] [] Required := by
  refine collision 1 5 7 10 31 ?_
  decide +kernel

theorem step183865 : Forces 14 118 17 [1,6,8,0,4,13,11,12,10,9,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step183866 : Forces 14 118 17 [1,6,8,16,4,13,11,12,10,9,0,3,2] [] Required := by
  refine collision 0 4 7 10 31 ?_
  decide +kernel

theorem step183867 : Forces 14 118 17 [1,6,8,0,4,13,11,12,10,9,16,3,2] [] Required := by
  refine collision 8 10 10 12 19 ?_
  decide +kernel

theorem step178645 : Forces 14 118 16 [1,6,8,0,4,13,11,12,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step183865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183866⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183867⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169664 : Forces 14 118 15 [1,6,8,0,4,13,11,12,10,9,0,3,2] [] Required := by
  refine advance 0 3 ?_ step178645
  decide +kernel

theorem step152777 : Forces 14 118 14 [1,6,8,0,4,13,11,12,10,9,0,3,2] [] Required := by
  refine advance 1 3 ?_ step169664
  decide +kernel

theorem step152778 : Forces 14 118 14 [1,6,8,0,4,0,11,12,10,9,13,3,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step118149 : Forces 14 118 13 [1,6,8,0,4,0,11,12,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step152775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152776⟩, True.intro⟩, step152777⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152778⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118150 : Forces 14 118 13 [1,6,8,0,4,0,11,0,10,9,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step71373 : Forces 14 118 12 [1,6,8,0,4,0,11,0,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step118146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118147⟩, True.intro⟩, step118148⟩, True.intro⟩, step118149⟩, True.intro⟩, True.intro⟩, step118150⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118151 : Forces 14 118 13 [1,6,8,0,4,0,0,11,10,9,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4154c831478c41852082902),(2,p 0xd9ab51344731468841842082102),(2,p 0x1ab5913c63142108)] ?_
  decide +kernel

theorem step118152 : Forces 14 118 13 [1,6,8,12,4,0,0,11,10,9,0,3,2] [] Required := by
  refine collision 1 5 7 10 30 ?_
  decide +kernel

theorem step152779 : Forces 14 118 14 [1,6,8,0,4,12,0,11,10,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step152780 : Forces 14 118 14 [1,6,8,13,4,12,0,11,10,9,0,3,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step185904 : Forces 14 118 18 [1,6,8,0,4,12,13,11,10,9,0,3,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185905 : Forces 14 118 18 [1,6,8,17,4,12,13,11,10,9,0,3,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step185906 : Forces 14 118 18 [1,6,8,0,4,12,13,11,10,9,17,3,2] [] Required := by
  refine collision 4 7 9 12 29 ?_
  decide +kernel

theorem step183868 : Forces 14 118 17 [1,6,8,0,4,12,13,11,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step185904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185905⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185906⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178646 : Forces 14 118 16 [1,6,8,0,4,12,13,11,10,9,0,3,2] [] Required := by
  refine advance 4 6 ?_ step183868
  decide +kernel

theorem step169665 : Forces 14 118 15 [1,6,8,0,4,12,13,11,10,9,0,3,2] [] Required := by
  refine advance 0 3 ?_ step178646
  decide +kernel

theorem step152781 : Forces 14 118 14 [1,6,8,0,4,12,13,11,10,9,0,3,2] [] Required := by
  refine advance 1 3 ?_ step169665
  decide +kernel

theorem step152782 : Forces 14 118 14 [1,6,8,0,4,12,0,11,10,9,13,3,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step118153 : Forces 14 118 13 [1,6,8,0,4,12,0,11,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step152779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152780⟩, True.intro⟩, True.intro⟩, step152781⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152782⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152783 : Forces 14 118 14 [1,6,8,0,4,0,12,11,10,9,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step152784 : Forces 14 118 14 [1,6,8,13,4,0,12,11,10,9,0,3,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step183869 : Forces 14 118 17 [1,6,8,0,4,13,12,11,10,9,0,3,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step183870 : Forces 14 118 17 [1,6,8,16,4,13,12,11,10,9,0,3,2] [] Required := by
  refine collision 1 4 7 10 30 ?_
  decide +kernel

theorem step183871 : Forces 14 118 17 [1,6,8,0,4,13,12,11,10,9,16,3,2] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step178647 : Forces 14 118 16 [1,6,8,0,4,13,12,11,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step183869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183870⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183871⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169666 : Forces 14 118 15 [1,6,8,0,4,13,12,11,10,9,0,3,2] [] Required := by
  refine advance 0 3 ?_ step178647
  decide +kernel

theorem step152785 : Forces 14 118 14 [1,6,8,0,4,13,12,11,10,9,0,3,2] [] Required := by
  refine advance 1 3 ?_ step169666
  decide +kernel

theorem step152786 : Forces 14 118 14 [1,6,8,0,4,0,12,11,10,9,13,3,2] [] Required := by
  refine priced 9 [(1,p 0x44831468a41852082902),(2,p 0x318c)] ?_
  decide +kernel

theorem step118154 : Forces 14 118 13 [1,6,8,0,4,0,12,11,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step152783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152784⟩, True.intro⟩, step152785⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152786⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118155 : Forces 14 118 13 [1,6,8,0,4,0,0,11,10,9,12,3,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step71374 : Forces 14 118 12 [1,6,8,0,4,0,0,11,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step118151 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118152⟩, True.intro⟩, step118153⟩, step118154⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118155⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71375 : Forces 14 118 12 [1,6,8,0,4,0,0,0,10,9,11,3,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step37848 : Forces 14 118 11 [1,6,8,0,4,0,0,0,10,9,0,3,2] [] Required := by
  refine splitGap ?_ step71370 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step71371⟩, True.intro⟩, step71372⟩, step71373⟩, step71374⟩, True.intro⟩, True.intro⟩, step71375⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37849 : Forces 14 118 11 [1,6,8,0,4,0,0,0,0,9,10,3,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step20393 : Forces 14 118 10 [1,6,8,0,4,0,0,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step37843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step37844⟩, True.intro⟩, step37845⟩, step37846⟩, step37847⟩, step37848⟩, True.intro⟩, step37849⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20394 : Forces 14 118 10 [1,6,8,0,4,0,0,0,0,0,9,3,2] [] Required := by
  refine collision 1 3 10 13 14 ?_
  decide +kernel

theorem step10854 : Forces 14 118 9 [1,6,0,8,4,0,0,0,0,0,0,3,2] [] Required := by
  refine priced 9997 [(345,p 0x1b6db5d54c8314418834518828c2),(345,p 0x1b6db5534c8314398834518828c2),(344,p 0x1b6db55344831439882c518828c2),(345,p 0xb5ac9a239ce)] ?_
  decide +kernel

theorem step20395 : Forces 14 118 10 [1,6,0,0,4,8,0,0,0,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db5d524e610728f34518828c2),(2,p 0x1b6d555320e60e728d24418820c2),(2,p 0xdaa9a688e73091c318818c2)] ?_
  decide +kernel

end Pure14L118
