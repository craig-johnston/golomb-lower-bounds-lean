import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step37885 : Forces 14 118 11 [1,6,9,0,4,0,8,0,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e4c831478c41852082902),(2,p 0xdb6aaa4a0e44731468841842082102),(2,p 0xdaa9a6420e3c63142108)] ?_
  decide +kernel

theorem step37886 : Forces 14 118 11 [1,6,9,10,4,0,8,0,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c99062873103186),(2,p 0xdb6aaa4a0e4473143188),(2,p 0x6d54d321071e318a)] ?_
  decide +kernel

theorem step71472 : Forces 14 118 12 [1,6,9,0,4,10,8,0,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6d7290712830841478c41852082902),(2,p 0x36daaa92838841868841842082102),(2,p 0x1b5534c841c2108)] ?_
  decide +kernel

theorem step71473 : Forces 14 118 12 [1,6,9,11,4,10,8,0,0,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step71474 : Forces 14 118 12 [1,6,9,0,4,10,8,11,0,0,0,3,2] [] Required := by
  refine priced 9999 [(370,p 0x36db65250292712930949488e41862083102),(1852,p 0x6d55494a02908),(371,p 0x1b5494a42908)] ?_
  decide +kernel

theorem step71475 : Forces 14 118 12 [1,6,9,0,4,10,8,0,11,0,0,3,2] [] Required := by
  refine priced 10002 [(513,p 0x36d9aa495290712830941478c41862083102),(1538,p 0xdaa52924c841c2908),(257,p 0x36a94a4884202108),(1282,p 0x5294)] ?_
  decide +kernel

theorem step118182 : Forces 14 118 13 [1,6,9,0,4,10,8,0,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step118183 : Forces 14 118 13 [1,6,9,12,4,10,8,0,0,11,0,3,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step152917 : Forces 14 118 14 [1,6,9,0,4,10,8,12,0,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step152918 : Forces 14 118 14 [1,6,9,13,4,10,8,12,0,11,0,3,2] [] Required := by
  refine collision 2 4 4 7 22 ?_
  decide +kernel

theorem step185910 : Forces 14 118 18 [1,6,9,0,4,10,8,12,13,11,0,3,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185911 : Forces 14 118 18 [1,6,9,17,4,10,8,12,13,11,0,3,2] [] Required := by
  refine collision 1 5 7 10 36 ?_
  decide +kernel

theorem step185912 : Forces 14 118 18 [1,6,9,0,4,10,8,12,13,11,17,3,2] [] Required := by
  refine collision 4 7 10 13 22 ?_
  decide +kernel

theorem step183873 : Forces 14 118 17 [1,6,9,0,4,10,8,12,13,11,0,3,2] [] Required := by
  refine splitGap ?_ step185910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185911⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185912⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178690 : Forces 14 118 16 [1,6,9,0,4,10,8,12,13,11,0,3,2] [] Required := by
  refine advance 0 3 ?_ step183873
  decide +kernel

theorem step169805 : Forces 14 118 15 [1,6,9,0,4,10,8,12,13,11,0,3,2] [] Required := by
  refine advance 1 3 ?_ step178690
  decide +kernel

theorem step152919 : Forces 14 118 14 [1,6,9,0,4,10,8,12,13,11,0,3,2] [] Required := by
  refine advance 4 6 ?_ step169805
  decide +kernel

theorem step152920 : Forces 14 118 14 [1,6,9,0,4,10,8,12,0,11,13,3,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step118184 : Forces 14 118 13 [1,6,9,0,4,10,8,12,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step152917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152918⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152919⟩, True.intro⟩, step152920⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152921 : Forces 14 118 14 [1,6,9,0,4,10,8,0,12,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step152922 : Forces 14 118 14 [1,6,9,13,4,10,8,0,12,11,0,3,2] [] Required := by
  refine collision 2 4 4 7 22 ?_
  decide +kernel

theorem step185913 : Forces 14 118 18 [1,6,9,0,4,10,8,13,12,11,0,3,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185914 : Forces 14 118 18 [1,6,9,17,4,10,8,13,12,11,0,3,2] [] Required := by
  refine collision 1 5 7 10 36 ?_
  decide +kernel

theorem step185915 : Forces 14 118 18 [1,6,9,0,4,10,8,13,12,11,17,3,2] [] Required := by
  refine collision 4 7 10 13 22 ?_
  decide +kernel

theorem step183874 : Forces 14 118 17 [1,6,9,0,4,10,8,13,12,11,0,3,2] [] Required := by
  refine splitGap ?_ step185913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185914⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185915⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178691 : Forces 14 118 16 [1,6,9,0,4,10,8,13,12,11,0,3,2] [] Required := by
  refine advance 0 3 ?_ step183874
  decide +kernel

theorem step169806 : Forces 14 118 15 [1,6,9,0,4,10,8,13,12,11,0,3,2] [] Required := by
  refine advance 1 3 ?_ step178691
  decide +kernel

theorem step152923 : Forces 14 118 14 [1,6,9,0,4,10,8,13,12,11,0,3,2] [] Required := by
  refine advance 4 6 ?_ step169806
  decide +kernel

theorem step152924 : Forces 14 118 14 [1,6,9,0,4,10,8,0,12,11,13,3,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step118185 : Forces 14 118 13 [1,6,9,0,4,10,8,0,12,11,0,3,2] [] Required := by
  refine splitGap ?_ step152921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152922⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152923⟩, True.intro⟩, True.intro⟩, step152924⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118186 : Forces 14 118 13 [1,6,9,0,4,10,8,0,0,11,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step71476 : Forces 14 118 12 [1,6,9,0,4,10,8,0,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step118182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118183⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118184⟩, step118185⟩, True.intro⟩, step118186⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71477 : Forces 14 118 12 [1,6,9,0,4,10,8,0,0,0,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step37887 : Forces 14 118 11 [1,6,9,0,4,10,8,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step71472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step71473⟩, True.intro⟩, True.intro⟩, True.intro⟩, step71474⟩, step71475⟩, step71476⟩, step71477⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71478 : Forces 14 118 12 [1,6,9,0,4,0,8,10,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step71479 : Forces 14 118 12 [1,6,9,11,4,0,8,10,0,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step71480 : Forces 14 118 12 [1,6,9,0,4,11,8,10,0,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step118187 : Forces 14 118 13 [1,6,9,0,4,0,8,10,11,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step118188 : Forces 14 118 13 [1,6,9,12,4,0,8,10,11,0,0,3,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step118189 : Forces 14 118 13 [1,6,9,0,4,12,8,10,11,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step152925 : Forces 14 118 14 [1,6,9,0,4,0,8,10,11,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step152926 : Forces 14 118 14 [1,6,9,13,4,0,8,10,11,12,0,3,2] [] Required := by
  refine collision 0 5 7 10 33 ?_
  decide +kernel

theorem step152927 : Forces 14 118 14 [1,6,9,0,4,13,8,10,11,12,0,3,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step152928 : Forces 14 118 14 [1,6,9,0,4,0,8,10,11,12,13,3,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step118190 : Forces 14 118 13 [1,6,9,0,4,0,8,10,11,12,0,3,2] [] Required := by
  refine splitGap ?_ step152925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152926⟩, True.intro⟩, step152927⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152928⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118191 : Forces 14 118 13 [1,6,9,0,4,0,8,10,11,0,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step71481 : Forces 14 118 12 [1,6,9,0,4,0,8,10,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step118187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118188⟩, True.intro⟩, step118189⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118190⟩, step118191⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118192 : Forces 14 118 13 [1,6,9,0,4,0,8,10,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step118193 : Forces 14 118 13 [1,6,9,12,4,0,8,10,0,11,0,3,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step118194 : Forces 14 118 13 [1,6,9,0,4,12,8,10,0,11,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step152929 : Forces 14 118 14 [1,6,9,0,4,0,8,10,12,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step152930 : Forces 14 118 14 [1,6,9,13,4,0,8,10,12,11,0,3,2] [] Required := by
  refine collision 0 5 7 10 33 ?_
  decide +kernel

theorem step169807 : Forces 14 118 15 [1,6,9,0,4,13,8,10,12,11,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step169808 : Forces 14 118 15 [1,6,9,14,4,13,8,10,12,11,0,3,2] [] Required := by
  refine collision 2 4 8 10 23 ?_
  decide +kernel

theorem step169809 : Forces 14 118 15 [1,6,9,0,4,13,8,10,12,11,14,3,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step152931 : Forces 14 118 14 [1,6,9,0,4,13,8,10,12,11,0,3,2] [] Required := by
  refine splitGap ?_ step169807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169808⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169809⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152932 : Forces 14 118 14 [1,6,9,0,4,0,8,10,12,11,13,3,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step118195 : Forces 14 118 13 [1,6,9,0,4,0,8,10,12,11,0,3,2] [] Required := by
  refine splitGap ?_ step152929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152930⟩, True.intro⟩, step152931⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152932⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118196 : Forces 14 118 13 [1,6,9,0,4,0,8,10,0,11,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step71482 : Forces 14 118 12 [1,6,9,0,4,0,8,10,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step118192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118193⟩, True.intro⟩, step118194⟩, True.intro⟩, True.intro⟩, step118195⟩, True.intro⟩, step118196⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71483 : Forces 14 118 12 [1,6,9,0,4,0,8,10,0,0,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step37888 : Forces 14 118 11 [1,6,9,0,4,0,8,10,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step71478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step71479⟩, True.intro⟩, step71480⟩, True.intro⟩, True.intro⟩, step71481⟩, step71482⟩, step71483⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71484 : Forces 14 118 12 [1,6,9,0,4,0,8,0,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step71485 : Forces 14 118 12 [1,6,9,11,4,0,8,0,10,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step71486 : Forces 14 118 12 [1,6,9,0,4,11,8,0,10,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step118197 : Forces 14 118 13 [1,6,9,0,4,0,8,11,10,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step118198 : Forces 14 118 13 [1,6,9,12,4,0,8,11,10,0,0,3,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step118199 : Forces 14 118 13 [1,6,9,0,4,12,8,11,10,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step152933 : Forces 14 118 14 [1,6,9,0,4,0,8,11,10,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step152934 : Forces 14 118 14 [1,6,9,13,4,0,8,11,10,12,0,3,2] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step152935 : Forces 14 118 14 [1,6,9,0,4,13,8,11,10,12,0,3,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step152936 : Forces 14 118 14 [1,6,9,0,4,0,8,11,10,12,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step118200 : Forces 14 118 13 [1,6,9,0,4,0,8,11,10,12,0,3,2] [] Required := by
  refine splitGap ?_ step152933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152934⟩, True.intro⟩, step152935⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152936⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118201 : Forces 14 118 13 [1,6,9,0,4,0,8,11,10,0,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step71487 : Forces 14 118 12 [1,6,9,0,4,0,8,11,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step118197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118198⟩, True.intro⟩, step118199⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118200⟩, step118201⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118202 : Forces 14 118 13 [1,6,9,0,4,0,8,0,10,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step118203 : Forces 14 118 13 [1,6,9,12,4,0,8,0,10,11,0,3,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step118204 : Forces 14 118 13 [1,6,9,0,4,12,8,0,10,11,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step152937 : Forces 14 118 14 [1,6,9,0,4,0,8,12,10,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step152938 : Forces 14 118 14 [1,6,9,13,4,0,8,12,10,11,0,3,2] [] Required := by
  refine collision 0 5 7 10 33 ?_
  decide +kernel

theorem step152939 : Forces 14 118 14 [1,6,9,0,4,13,8,12,10,11,0,3,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step152940 : Forces 14 118 14 [1,6,9,0,4,0,8,12,10,11,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step118205 : Forces 14 118 13 [1,6,9,0,4,0,8,12,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step152937 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152938⟩, True.intro⟩, step152939⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152940⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118206 : Forces 14 118 13 [1,6,9,0,4,0,8,0,10,11,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step71488 : Forces 14 118 12 [1,6,9,0,4,0,8,0,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step118202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118203⟩, True.intro⟩, step118204⟩, True.intro⟩, step118205⟩, True.intro⟩, True.intro⟩, step118206⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71489 : Forces 14 118 12 [1,6,9,0,4,0,8,0,10,0,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step37889 : Forces 14 118 11 [1,6,9,0,4,0,8,0,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step71484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step71485⟩, True.intro⟩, step71486⟩, True.intro⟩, step71487⟩, True.intro⟩, step71488⟩, step71489⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71490 : Forces 14 118 12 [1,6,9,0,4,0,8,0,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step71491 : Forces 14 118 12 [1,6,9,11,4,0,8,0,0,10,0,3,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step71492 : Forces 14 118 12 [1,6,9,0,4,11,8,0,0,10,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step118207 : Forces 14 118 13 [1,6,9,0,4,0,8,11,0,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step118208 : Forces 14 118 13 [1,6,9,12,4,0,8,11,0,10,0,3,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step118209 : Forces 14 118 13 [1,6,9,0,4,12,8,11,0,10,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step152941 : Forces 14 118 14 [1,6,9,0,4,0,8,11,12,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step152942 : Forces 14 118 14 [1,6,9,13,4,0,8,11,12,10,0,3,2] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step169810 : Forces 14 118 15 [1,6,9,0,4,13,8,11,12,10,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step169811 : Forces 14 118 15 [1,6,9,14,4,13,8,11,12,10,0,3,2] [] Required := by
  refine collision 1 5 7 10 33 ?_
  decide +kernel

theorem step169812 : Forces 14 118 15 [1,6,9,0,4,13,8,11,12,10,14,3,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step152943 : Forces 14 118 14 [1,6,9,0,4,13,8,11,12,10,0,3,2] [] Required := by
  refine splitGap ?_ step169810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169811⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169812⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step152944 : Forces 14 118 14 [1,6,9,0,4,0,8,11,12,10,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step118210 : Forces 14 118 13 [1,6,9,0,4,0,8,11,12,10,0,3,2] [] Required := by
  refine splitGap ?_ step152941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152942⟩, True.intro⟩, step152943⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152944⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118211 : Forces 14 118 13 [1,6,9,0,4,0,8,11,0,10,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step71493 : Forces 14 118 12 [1,6,9,0,4,0,8,11,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step118207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118208⟩, True.intro⟩, step118209⟩, True.intro⟩, True.intro⟩, step118210⟩, True.intro⟩, step118211⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118212 : Forces 14 118 13 [1,6,9,0,4,0,8,0,11,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step118213 : Forces 14 118 13 [1,6,9,12,4,0,8,0,11,10,0,3,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step118214 : Forces 14 118 13 [1,6,9,0,4,12,8,0,11,10,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step152945 : Forces 14 118 14 [1,6,9,0,4,0,8,12,11,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step152946 : Forces 14 118 14 [1,6,9,13,4,0,8,12,11,10,0,3,2] [] Required := by
  refine collision 0 5 7 10 33 ?_
  decide +kernel

theorem step152947 : Forces 14 118 14 [1,6,9,0,4,13,8,12,11,10,0,3,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step152948 : Forces 14 118 14 [1,6,9,0,4,0,8,12,11,10,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step118215 : Forces 14 118 13 [1,6,9,0,4,0,8,12,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step152945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152946⟩, True.intro⟩, step152947⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152948⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118216 : Forces 14 118 13 [1,6,9,0,4,0,8,0,11,10,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step71494 : Forces 14 118 12 [1,6,9,0,4,0,8,0,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step118212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118213⟩, True.intro⟩, step118214⟩, True.intro⟩, step118215⟩, True.intro⟩, True.intro⟩, step118216⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71495 : Forces 14 118 12 [1,6,9,0,4,0,8,0,0,10,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step37890 : Forces 14 118 11 [1,6,9,0,4,0,8,0,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step71490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step71491⟩, True.intro⟩, step71492⟩, True.intro⟩, step71493⟩, step71494⟩, True.intro⟩, step71495⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37891 : Forces 14 118 11 [1,6,9,0,4,0,8,0,0,0,10,3,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step20404 : Forces 14 118 10 [1,6,9,0,4,0,8,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step37885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step37886⟩, True.intro⟩, step37887⟩, True.intro⟩, step37888⟩, step37889⟩, step37890⟩, step37891⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20405 : Forces 14 118 10 [1,6,0,9,4,0,8,0,0,0,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0xdb6dae520e4c8314418834518828c2),(527,p 0xdb6caa4a0e44831439882c518828c2),(526,p 0x2d6b264210)] ?_
  decide +kernel

theorem step37892 : Forces 14 118 11 [1,6,0,0,4,9,8,0,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e250610828f34518828c2),(2,p 0x6db555250710830d24418820c2),(2,p 0x36aa699083891c318818c2)] ?_
  decide +kernel

theorem step37893 : Forces 14 118 11 [1,6,10,0,4,9,8,0,0,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step37894 : Forces 14 118 11 [1,6,0,10,4,9,8,0,0,0,0,3,2] [] Required := by
  refine priced 10002 [(877,p 0x6db6d52907128308414420834518828c2),(176,p 0x1b6d54c941c420c2c418820c2),(351,p 0x36aa64210)] ?_
  decide +kernel

theorem step71496 : Forces 14 118 12 [1,6,0,0,4,9,8,10,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x36db65a50292712930f34518828c2),(2,p 0x1b6d5292812938d24418820c2),(2,p 0xdaa99294091c318818c2)] ?_
  decide +kernel

theorem step71497 : Forces 14 118 12 [1,6,11,0,4,9,8,10,0,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step71498 : Forces 14 118 12 [1,6,0,11,4,9,8,10,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c4a4c34518828c2),(2,p 0x6db54a4a04a4e24418820c2),(2,p 0x36aa64a501c318818c2)] ?_
  decide +kernel

theorem step71499 : Forces 14 118 12 [1,6,0,0,4,9,8,10,11,0,0,3,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step118217 : Forces 14 118 13 [1,6,0,0,4,9,8,10,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step118218 : Forces 14 118 13 [1,6,12,0,4,9,8,10,0,11,0,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step118219 : Forces 14 118 13 [1,6,0,12,4,9,8,10,0,11,0,3,2] [] Required := by
  refine priced 10001 [(741,p 0x6cd5a8d96940a49c4a4c34518828c2),(370,p 0x366ad454a4a04a4e2c418820c2)] ?_
  decide +kernel

theorem step118220 : Forces 14 118 13 [1,6,0,0,4,9,8,10,12,11,0,3,2] [] Required := by
  refine priced 10002 [(500,p 0x366ad435691ab4113c618830c2),(167,p 0xd9ab50d1c318818c2),(1000,p 0x1ab58b1c318818c2)] ?_
  decide +kernel

theorem step118221 : Forces 14 118 13 [1,6,0,0,4,9,8,10,0,11,12,3,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step71500 : Forces 14 118 12 [1,6,0,0,4,9,8,10,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step118217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118218⟩, step118219⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118220⟩, True.intro⟩, step118221⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71501 : Forces 14 118 12 [1,6,0,0,4,9,8,10,0,0,11,3,2] [] Required := by
  refine priced 8 [(1,p 0x36a92940d1c318818c2),(1,p 0x2a992940b1c318818c2),(1,p 0x1525291618c6),(1,p 0x1525291218c6)] ?_
  decide +kernel

theorem step37895 : Forces 14 118 11 [1,6,0,0,4,9,8,10,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step71496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71497⟩, step71498⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step71499⟩, step71500⟩, step71501⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37896 : Forces 14 118 11 [1,6,0,0,4,9,8,0,10,0,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x6db35492a520e250612828f34518828c2),(1,p 0x1b5ca524990838b1c318818c2)] ?_
  decide +kernel

theorem step71502 : Forces 14 118 12 [1,6,0,0,4,9,8,0,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step71503 : Forces 14 118 12 [1,6,11,0,4,9,8,0,0,10,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step71504 : Forces 14 118 12 [1,6,0,11,4,9,8,0,0,10,0,3,2] [] Required := by
  refine priced 10000 [(885,p 0x366ad46d52907128308414420834518828c2),(88,p 0xd9ab51954941c420c2c418820c2),(89,p 0xd9ab5154c841c420c24418820c2),(265,p 0x356b264210)] ?_
  decide +kernel

theorem step118222 : Forces 14 118 13 [1,6,0,0,4,9,8,11,0,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step118223 : Forces 14 118 13 [1,6,12,0,4,9,8,11,0,10,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step118224 : Forces 14 118 13 [1,6,0,12,4,9,8,11,0,10,0,3,2] [] Required := by
  refine priced 10001 [(741,p 0x6cd5a8d96940a49c4a4c34518828c2),(370,p 0x366ad454a4a04a4e2c418820c2)] ?_
  decide +kernel

theorem step169813 : Forces 14 118 15 [1,6,0,0,4,9,8,11,12,10,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step169814 : Forces 14 118 15 [1,6,14,0,4,9,8,11,12,10,0,3,2] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step169815 : Forces 14 118 15 [1,6,0,14,4,9,8,11,12,10,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad034518828c2),(2,p 0x366ad424418820c2),(2,p 0x6ad61c318818c2)] ?_
  decide +kernel

theorem step169816 : Forces 14 118 15 [1,6,0,0,4,9,8,11,12,10,14,3,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step152949 : Forces 14 118 14 [1,6,0,0,4,9,8,11,12,10,0,3,2] [] Required := by
  refine splitGap ?_ step169813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169814⟩, step169815⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169816⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118225 : Forces 14 118 13 [1,6,0,0,4,9,8,11,12,10,0,3,2] [] Required := by
  refine advance 4 6 ?_ step152949
  decide +kernel

theorem step118226 : Forces 14 118 13 [1,6,0,0,4,9,8,11,0,10,12,3,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step71505 : Forces 14 118 12 [1,6,0,0,4,9,8,11,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step118222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118223⟩, step118224⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118225⟩, True.intro⟩, step118226⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71506 : Forces 14 118 12 [1,6,0,0,4,9,8,0,11,10,0,3,2] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step71507 : Forces 14 118 12 [1,6,0,0,4,9,8,0,0,10,11,3,2] [] Required := by
  refine collision 4 7 9 11 21 ?_
  decide +kernel

theorem step37897 : Forces 14 118 11 [1,6,0,0,4,9,8,0,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step71502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71503⟩, step71504⟩, True.intro⟩, True.intro⟩, True.intro⟩, step71505⟩, step71506⟩, True.intro⟩, step71507⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37898 : Forces 14 118 11 [1,6,0,0,4,9,8,0,0,0,10,3,2] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step20406 : Forces 14 118 10 [1,6,0,0,4,9,8,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step37892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37893⟩, step37894⟩, True.intro⟩, True.intro⟩, True.intro⟩, step37895⟩, step37896⟩, step37897⟩, step37898⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37899 : Forces 14 118 11 [1,6,0,0,4,0,8,9,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f34518828c2),(2,p 0xdb6a94940949c88e628d24418820c2),(2,p 0x6d54c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step37900 : Forces 14 118 11 [1,6,10,0,4,0,8,9,0,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step71508 : Forces 14 118 12 [1,6,0,10,4,0,8,9,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398834518828c2),(2,p 0x6db54a4a04a4e447314318824418820c2),(2,p 0x1b55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step71509 : Forces 14 118 12 [1,6,11,10,4,0,8,9,0,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step71510 : Forces 14 118 12 [1,6,0,10,4,11,8,9,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c4a4c34518828c2),(2,p 0x6db54a4a04a4e24418820c2),(2,p 0x36aa64a501c318818c2)] ?_
  decide +kernel

theorem step118227 : Forces 14 118 13 [1,6,0,10,4,0,8,9,11,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step118228 : Forces 14 118 13 [1,6,12,10,4,0,8,9,11,0,0,3,2] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step118229 : Forces 14 118 13 [1,6,0,10,4,12,8,9,11,0,0,3,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step118230 : Forces 14 118 13 [1,6,0,10,4,0,8,9,11,12,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c8314398834518828c2)] ?_
  decide +kernel

theorem step118231 : Forces 14 118 13 [1,6,0,10,4,0,8,9,11,0,12,3,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step71511 : Forces 14 118 12 [1,6,0,10,4,0,8,9,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step118227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118228⟩, True.intro⟩, True.intro⟩, step118229⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118230⟩, step118231⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71512 : Forces 14 118 12 [1,6,0,10,4,0,8,9,0,11,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0x366ad46ca4a0524e4c8314418834518828c2),(527,p 0x366ad46ca4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step71513 : Forces 14 118 12 [1,6,0,10,4,0,8,9,0,0,11,3,2] [] Required := by
  refine collision 3 5 10 12 14 ?_
  decide +kernel

theorem step37901 : Forces 14 118 11 [1,6,0,10,4,0,8,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step71508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71509⟩, True.intro⟩, True.intro⟩, step71510⟩, True.intro⟩, True.intro⟩, step71511⟩, step71512⟩, step71513⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71514 : Forces 14 118 12 [1,6,0,0,4,10,8,9,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x36db65a50292712930f34518828c2),(2,p 0x1b6d5292812938d24418820c2),(2,p 0xdaa99294091c318818c2)] ?_
  decide +kernel

theorem step71515 : Forces 14 118 12 [1,6,11,0,4,10,8,9,0,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step71516 : Forces 14 118 12 [1,6,0,11,4,10,8,9,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c4a4c34518828c2),(2,p 0x6db54a4a04a4e24418820c2),(2,p 0x36aa64a501c318818c2)] ?_
  decide +kernel

theorem step71517 : Forces 14 118 12 [1,6,0,0,4,10,8,9,11,0,0,3,2] [] Required := by
  refine priced 9997 [(286,p 0x36d9aa48d5205a8e294614a2913c618830c2),(285,p 0xdb66a922d4814a39134518828c2),(1143,p 0x36a94a48b1c318818c2)] ?_
  decide +kernel

theorem step118232 : Forces 14 118 13 [1,6,0,0,4,10,8,9,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step118233 : Forces 14 118 13 [1,6,12,0,4,10,8,9,0,11,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step118234 : Forces 14 118 13 [1,6,0,12,4,10,8,9,0,11,0,3,2] [] Required := by
  refine priced 10001 [(741,p 0x6cd5a8d96940a49c4a4c34518828c2),(370,p 0x366ad454a4a04a4e2c418820c2)] ?_
  decide +kernel

theorem step118235 : Forces 14 118 13 [1,6,0,0,4,10,8,9,12,11,0,3,2] [] Required := by
  refine priced 9997 [(526,p 0x6cd5a86ad2356816b3913c618830c2),(1053,p 0x1ab58b1c318818c2)] ?_
  decide +kernel

theorem step118236 : Forces 14 118 13 [1,6,0,0,4,10,8,9,0,11,12,3,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step71518 : Forces 14 118 12 [1,6,0,0,4,10,8,9,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step118232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118233⟩, step118234⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118235⟩, True.intro⟩, step118236⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71519 : Forces 14 118 12 [1,6,0,0,4,10,8,9,0,0,11,3,2] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step37902 : Forces 14 118 11 [1,6,0,0,4,10,8,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step71514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71515⟩, step71516⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step71517⟩, step71518⟩, step71519⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71520 : Forces 14 118 12 [1,6,0,0,4,0,8,9,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step71521 : Forces 14 118 12 [1,6,11,0,4,0,8,9,10,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step118237 : Forces 14 118 13 [1,6,0,11,4,0,8,9,10,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step118238 : Forces 14 118 13 [1,6,12,11,4,0,8,9,10,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step118239 : Forces 14 118 13 [1,6,0,11,4,12,8,9,10,0,0,3,2] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step118240 : Forces 14 118 13 [1,6,0,11,4,0,8,9,10,12,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c8314398834518828c2)] ?_
  decide +kernel

theorem step118241 : Forces 14 118 13 [1,6,0,11,4,0,8,9,10,0,12,3,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step71522 : Forces 14 118 12 [1,6,0,11,4,0,8,9,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step118237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118238⟩, True.intro⟩, True.intro⟩, step118239⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118240⟩, step118241⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71523 : Forces 14 118 12 [1,6,0,0,4,11,8,9,10,0,0,3,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step118242 : Forces 14 118 13 [1,6,0,0,4,0,8,9,10,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step118243 : Forces 14 118 13 [1,6,12,0,4,0,8,9,10,11,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step118244 : Forces 14 118 13 [1,6,0,12,4,0,8,9,10,11,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c8314398834518828c2)] ?_
  decide +kernel

theorem step152950 : Forces 14 118 14 [1,6,0,0,4,12,8,9,10,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step152951 : Forces 14 118 14 [1,6,13,0,4,12,8,9,10,11,0,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step152952 : Forces 14 118 14 [1,6,0,13,4,12,8,9,10,11,0,3,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step152953 : Forces 14 118 14 [1,6,0,0,4,12,8,9,10,11,13,3,2] [] Required := by
  refine collision 4 6 10 12 16 ?_
  decide +kernel

theorem step118245 : Forces 14 118 13 [1,6,0,0,4,12,8,9,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step152950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152951⟩, step152952⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152953⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118246 : Forces 14 118 13 [1,6,0,0,4,0,8,9,10,11,12,3,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step71524 : Forces 14 118 12 [1,6,0,0,4,0,8,9,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step118242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118243⟩, step118244⟩, True.intro⟩, step118245⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118246⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118247 : Forces 14 118 13 [1,6,0,0,4,0,8,9,10,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step118248 : Forces 14 118 13 [1,6,12,0,4,0,8,9,10,0,11,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step118249 : Forces 14 118 13 [1,6,0,12,4,0,8,9,10,0,11,3,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step118250 : Forces 14 118 13 [1,6,0,0,4,12,8,9,10,0,11,3,2] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step118251 : Forces 14 118 13 [1,6,0,0,4,0,8,9,10,12,11,3,2] [] Required := by
  refine priced 8 [(1,p 0x990628d2c518820c2)] ?_
  decide +kernel

theorem step71525 : Forces 14 118 12 [1,6,0,0,4,0,8,9,10,0,11,3,2] [] Required := by
  refine splitGap ?_ step118247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118248⟩, step118249⟩, True.intro⟩, step118250⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118251⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37903 : Forces 14 118 11 [1,6,0,0,4,0,8,9,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step71520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71521⟩, step71522⟩, True.intro⟩, step71523⟩, True.intro⟩, True.intro⟩, True.intro⟩, step71524⟩, step71525⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71526 : Forces 14 118 12 [1,6,0,0,4,0,8,9,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step71527 : Forces 14 118 12 [1,6,11,0,4,0,8,9,0,10,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step71528 : Forces 14 118 12 [1,6,0,11,4,0,8,9,0,10,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x366ad46ca4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step118252 : Forces 14 118 13 [1,6,0,0,4,11,8,9,0,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step118253 : Forces 14 118 13 [1,6,12,0,4,11,8,9,0,10,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step118254 : Forces 14 118 13 [1,6,0,12,4,11,8,9,0,10,0,3,2] [] Required := by
  refine priced 10001 [(741,p 0x6cd5a8d96940a49c4a4c34518828c2),(370,p 0x366ad454a4a04a4e2c418820c2)] ?_
  decide +kernel

theorem step152954 : Forces 14 118 14 [1,6,0,0,4,11,8,9,12,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step152955 : Forces 14 118 14 [1,6,13,0,4,11,8,9,12,10,0,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step152956 : Forces 14 118 14 [1,6,0,13,4,11,8,9,12,10,0,3,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step152957 : Forces 14 118 14 [1,6,0,0,4,11,8,9,12,10,13,3,2] [] Required := by
  refine collision 5 8 9 13 28 ?_
  decide +kernel

theorem step118255 : Forces 14 118 13 [1,6,0,0,4,11,8,9,12,10,0,3,2] [] Required := by
  refine splitGap ?_ step152954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152955⟩, step152956⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152957⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118256 : Forces 14 118 13 [1,6,0,0,4,11,8,9,0,10,12,3,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step71529 : Forces 14 118 12 [1,6,0,0,4,11,8,9,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step118252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118253⟩, step118254⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118255⟩, True.intro⟩, step118256⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118257 : Forces 14 118 13 [1,6,0,0,4,0,8,9,11,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step152958 : Forces 14 118 14 [1,6,12,0,4,0,8,9,11,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step152959 : Forces 14 118 14 [1,6,12,13,4,0,8,9,11,10,0,3,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step152960 : Forces 14 118 14 [1,6,12,0,4,13,8,9,11,10,0,3,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step152961 : Forces 14 118 14 [1,6,12,0,4,0,8,9,11,10,13,3,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step118258 : Forces 14 118 13 [1,6,12,0,4,0,8,9,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step152958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step152959⟩, True.intro⟩, step152960⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152961⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118259 : Forces 14 118 13 [1,6,0,12,4,0,8,9,11,10,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c8314398834518828c2)] ?_
  decide +kernel

theorem step118260 : Forces 14 118 13 [1,6,0,0,4,12,8,9,11,10,0,3,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step118261 : Forces 14 118 13 [1,6,0,0,4,0,8,9,11,10,12,3,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step71530 : Forces 14 118 12 [1,6,0,0,4,0,8,9,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step118257 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118258⟩, step118259⟩, True.intro⟩, step118260⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118261⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118262 : Forces 14 118 13 [1,6,0,0,4,0,8,9,0,10,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step118263 : Forces 14 118 13 [1,6,12,0,4,0,8,9,0,10,11,3,2] [] Required := by
  refine priced 10000 [(192,p 0x6cb4a0524e44831468a41852082902),(577,p 0x5ca4a04a4e44831468a41852082902),(1539,p 0x2a4a503c63142908)] ?_
  decide +kernel

theorem step118264 : Forces 14 118 13 [1,6,0,12,4,0,8,9,0,10,11,3,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step118265 : Forces 14 118 13 [1,6,0,0,4,12,8,9,0,10,11,3,2] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step118266 : Forces 14 118 13 [1,6,0,0,4,0,8,9,12,10,11,3,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step71531 : Forces 14 118 12 [1,6,0,0,4,0,8,9,0,10,11,3,2] [] Required := by
  refine splitGap ?_ step118262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118263⟩, step118264⟩, True.intro⟩, step118265⟩, True.intro⟩, True.intro⟩, step118266⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37904 : Forces 14 118 11 [1,6,0,0,4,0,8,9,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step71526 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71527⟩, step71528⟩, True.intro⟩, step71529⟩, True.intro⟩, True.intro⟩, step71530⟩, True.intro⟩, step71531⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71532 : Forces 14 118 12 [1,6,0,0,4,0,8,9,0,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c990628f34518828c2),(2,p 0x36a94940949c88e628d24418820c2),(2,p 0x154c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step71533 : Forces 14 118 12 [1,6,11,0,4,0,8,9,0,0,10,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step71534 : Forces 14 118 12 [1,6,0,11,4,0,8,9,0,0,10,3,2] [] Required := by
  refine collision 3 5 10 13 15 ?_
  decide +kernel

theorem step71535 : Forces 14 118 12 [1,6,0,0,4,11,8,9,0,0,10,3,2] [] Required := by
  refine collision 4 6 10 13 15 ?_
  decide +kernel

theorem step118267 : Forces 14 118 13 [1,6,0,0,4,0,8,9,11,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step169817 : Forces 14 118 15 [1,6,12,0,4,0,8,9,11,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c831478c41852082902),(2,p 0x6ca524529044731468841842082102),(2,p 0x52943c63142108)] ?_
  decide +kernel

theorem step169818 : Forces 14 118 15 [1,6,12,14,4,0,8,9,11,0,10,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step169819 : Forces 14 118 15 [1,6,12,0,4,14,8,9,11,0,10,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step183875 : Forces 14 118 17 [1,6,12,0,4,0,8,9,11,14,10,3,2] [16] Required := by
  refine priced 58 [(4,p 0x4c831478c41852082902),(2,p 0x44731468841842082102),(2,p 0x3c63142108)] ?_
  decide +kernel

theorem step183876 : Forces 14 118 17 [1,6,12,16,4,0,8,9,11,14,10,3,2] [] Required := by
  refine collision 1 5 8 12 38 ?_
  decide +kernel

theorem step183877 : Forces 14 118 17 [1,6,12,0,4,16,8,9,11,14,10,3,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step178692 : Forces 14 118 16 [1,6,12,0,4,0,8,9,11,14,10,3,2] [] Required := by
  refine splitGap ?_ step183875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183876⟩, True.intro⟩, step183877⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169820 : Forces 14 118 15 [1,6,12,0,4,0,8,9,11,14,10,3,2] [] Required := by
  refine advance 10 13 ?_ step178692
  decide +kernel

theorem step152962 : Forces 14 118 14 [1,6,12,0,4,0,8,9,11,0,10,3,2] [] Required := by
  refine splitGap ?_ step169817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169818⟩, True.intro⟩, step169819⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169820⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118268 : Forces 14 118 13 [1,6,12,0,4,0,8,9,11,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step152962
  decide +kernel

theorem step169821 : Forces 14 118 15 [1,6,0,12,4,0,8,9,11,0,10,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step169822 : Forces 14 118 15 [1,6,14,12,4,0,8,9,11,0,10,3,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step169823 : Forces 14 118 15 [1,6,0,12,4,14,8,9,11,0,10,3,2] [] Required := by
  refine priced 1 [(1,p 0xa52818c6)] ?_
  decide +kernel

theorem step169824 : Forces 14 118 15 [1,6,0,12,4,0,8,9,11,14,10,3,2] [] Required := by
  refine priced 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step152963 : Forces 14 118 14 [1,6,0,12,4,0,8,9,11,0,10,3,2] [] Required := by
  refine splitGap ?_ step169821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169822⟩, True.intro⟩, True.intro⟩, step169823⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169824⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118269 : Forces 14 118 13 [1,6,0,12,4,0,8,9,11,0,10,3,2] [] Required := by
  refine advance 10 12 ?_ step152963
  decide +kernel

theorem step118270 : Forces 14 118 13 [1,6,0,0,4,12,8,9,11,0,10,3,2] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step118271 : Forces 14 118 13 [1,6,0,0,4,0,8,9,11,12,10,3,2] [] Required := by
  refine priced 8 [(1,p 0x990628d2c518820c2)] ?_
  decide +kernel

theorem step71536 : Forces 14 118 12 [1,6,0,0,4,0,8,9,11,0,10,3,2] [] Required := by
  refine splitGap ?_ step118267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118268⟩, step118269⟩, True.intro⟩, step118270⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118271⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118272 : Forces 14 118 13 [1,6,0,0,4,0,8,9,0,11,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step118273 : Forces 14 118 13 [1,6,12,0,4,0,8,9,0,11,10,3,2] [] Required := by
  refine priced 10000 [(192,p 0x6cb4a0524e44831468a41852082902),(577,p 0x5ca4a04a4e44831468a41852082902),(1539,p 0x2a4a503c63142908)] ?_
  decide +kernel

theorem step118274 : Forces 14 118 13 [1,6,0,12,4,0,8,9,0,11,10,3,2] [] Required := by
  refine priced 20 [(1,p 0x6cb4a0524e44831439882c518828c2),(1,p 0x6ca4a04a4e44831439882c518828c2),(2,p 0x4a5234631418c6)] ?_
  decide +kernel

theorem step118275 : Forces 14 118 13 [1,6,0,0,4,12,8,9,0,11,10,3,2] [] Required := by
  refine collision 4 7 9 12 24 ?_
  decide +kernel

theorem step118276 : Forces 14 118 13 [1,6,0,0,4,0,8,9,12,11,10,3,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step71537 : Forces 14 118 12 [1,6,0,0,4,0,8,9,0,11,10,3,2] [] Required := by
  refine splitGap ?_ step118272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118273⟩, step118274⟩, True.intro⟩, step118275⟩, True.intro⟩, True.intro⟩, step118276⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37905 : Forces 14 118 11 [1,6,0,0,4,0,8,9,0,0,10,3,2] [] Required := by
  refine splitGap ?_ step71532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71533⟩, step71534⟩, True.intro⟩, step71535⟩, True.intro⟩, True.intro⟩, step71536⟩, step71537⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20407 : Forces 14 118 10 [1,6,0,0,4,0,8,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step37899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37900⟩, step37901⟩, True.intro⟩, step37902⟩, True.intro⟩, True.intro⟩, step37903⟩, step37904⟩, step37905⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
