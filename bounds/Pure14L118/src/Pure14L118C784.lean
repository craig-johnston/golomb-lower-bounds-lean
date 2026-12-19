import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step37920 : Forces 14 118 11 [1,6,0,0,4,0,8,0,0,0,9,3,2] [10] Required := by
  refine priced 58 [(4,p 0x6db5ca41c990628f34518828c2),(2,p 0x6d554941c88e628d24418820c2),(2,p 0x5534c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step37921 : Forces 14 118 11 [1,6,10,0,4,0,8,0,0,0,9,3,2] [] Required := by
  refine priced 9999 [(588,p 0x36daa4a0e44831468a41852082902),(392,p 0xdaa990838f1cc5162106),(785,p 0x2a9a2420e3c63142908),(1176,p 0xaa689083863182108),(784,p 0x2a99084063182108)] ?_
  decide +kernel

theorem step37922 : Forces 14 118 11 [1,6,0,10,4,0,8,0,0,0,9,3,2] [] Required := by
  refine collision 3 5 10 13 14 ?_
  decide +kernel

theorem step37923 : Forces 14 118 11 [1,6,0,0,4,10,8,0,0,0,9,3,2] [] Required := by
  refine collision 4 6 10 13 14 ?_
  decide +kernel

theorem step71598 : Forces 14 118 12 [1,6,0,0,4,0,8,10,0,0,9,3,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c990628f34518828c2),(2,p 0x36a94940949c88e628d24418820c2),(2,p 0x154c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step71599 : Forces 14 118 12 [1,6,11,0,4,0,8,10,0,0,9,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step71600 : Forces 14 118 12 [1,6,0,11,4,0,8,10,0,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0xa92948631818c6)] ?_
  decide +kernel

theorem step71601 : Forces 14 118 12 [1,6,0,0,4,11,8,10,0,0,9,3,2] [] Required := by
  refine priced 8 [(1,p 0x36a92940d1c318818c2),(1,p 0x2a992940b1c318818c2),(1,p 0x1525291618c6),(1,p 0x1525291218c6)] ?_
  decide +kernel

theorem step153014 : Forces 14 118 14 [1,6,0,0,4,0,8,10,11,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step178693 : Forces 14 118 16 [1,6,13,0,4,0,8,10,11,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c831478c41852082902),(2,p 0x6ca524529044731468841842082102),(2,p 0x52943c63142108)] ?_
  decide +kernel

theorem step178694 : Forces 14 118 16 [1,6,13,15,4,0,8,10,11,0,9,3,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step178695 : Forces 14 118 16 [1,6,13,0,4,15,8,10,11,0,9,3,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step178696 : Forces 14 118 16 [1,6,13,0,4,0,8,10,11,15,9,3,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step169842 : Forces 14 118 15 [1,6,13,0,4,0,8,10,11,0,9,3,2] [] Required := by
  refine splitGap ?_ step178693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178694⟩, True.intro⟩, step178695⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178696⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153015 : Forces 14 118 14 [1,6,13,0,4,0,8,10,11,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step169842
  decide +kernel

theorem step178697 : Forces 14 118 16 [1,6,0,13,4,0,8,10,11,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step178698 : Forces 14 118 16 [1,6,15,13,4,0,8,10,11,0,9,3,2] [] Required := by
  refine collision 1 3 7 9 21 ?_
  decide +kernel

theorem step178699 : Forces 14 118 16 [1,6,0,13,4,15,8,10,11,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0xa52818c6)] ?_
  decide +kernel

theorem step178700 : Forces 14 118 16 [1,6,0,13,4,0,8,10,11,15,9,3,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step169843 : Forces 14 118 15 [1,6,0,13,4,0,8,10,11,0,9,3,2] [] Required := by
  refine splitGap ?_ step178697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178698⟩, True.intro⟩, True.intro⟩, step178699⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178700⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153016 : Forces 14 118 14 [1,6,0,13,4,0,8,10,11,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step169843
  decide +kernel

theorem step153017 : Forces 14 118 14 [1,6,0,0,4,13,8,10,11,0,9,3,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step153018 : Forces 14 118 14 [1,6,0,0,4,0,8,10,11,13,9,3,2] [] Required := by
  refine priced 9998 [(545,p 0x992628f34518828c2),(364,p 0x890628d2c518828c2),(303,p 0x78e628b1c318818c2),(121,p 0x68c62891c318818c2)] ?_
  decide +kernel

theorem step118372 : Forces 14 118 13 [1,6,0,0,4,0,8,10,11,0,9,3,2] [] Required := by
  refine splitGap ?_ step153014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step153015⟩, step153016⟩, True.intro⟩, step153017⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153018⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71602 : Forces 14 118 12 [1,6,0,0,4,0,8,10,11,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step118372
  decide +kernel

theorem step71603 : Forces 14 118 12 [1,6,0,0,4,0,8,10,0,11,9,3,2] [] Required := by
  refine priced 9998 [(526,p 0xd96940a49c890628f2c518828c2),(527,p 0x5494a078e628b24318818c2),(526,p 0x5494a078e628b1c318818c2),(526,p 0x5494a078c628b1c318818c2)] ?_
  decide +kernel

theorem step37924 : Forces 14 118 11 [1,6,0,0,4,0,8,10,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step71598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71599⟩, step71600⟩, True.intro⟩, step71601⟩, True.intro⟩, True.intro⟩, step71602⟩, step71603⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71604 : Forces 14 118 12 [1,6,0,0,4,0,8,0,10,0,9,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step153019 : Forces 14 118 14 [1,6,11,0,4,0,8,0,10,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step153020 : Forces 14 118 14 [1,6,11,13,4,0,8,0,10,0,9,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step153021 : Forces 14 118 14 [1,6,11,0,4,13,8,0,10,0,9,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step178701 : Forces 14 118 16 [1,6,11,0,4,0,8,13,10,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c831478c41852082902),(2,p 0x6ca524529044731468841842082102),(2,p 0x52943c63142108)] ?_
  decide +kernel

theorem step178702 : Forces 14 118 16 [1,6,11,15,4,0,8,13,10,0,9,3,2] [] Required := by
  refine priced 11 [(1,p 0x6cd52452904483143188),(2,p 0x294a1a318a)] ?_
  decide +kernel

theorem step178703 : Forces 14 118 16 [1,6,11,0,4,15,8,13,10,0,9,3,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step183878 : Forces 14 118 17 [1,6,11,0,4,0,8,13,10,15,9,3,2] [16] Required := by
  refine priced 58 [(4,p 0x4c831478c41852082902),(2,p 0x44731468841842082102),(2,p 0x3c63142108)] ?_
  decide +kernel

theorem step183879 : Forces 14 118 17 [1,6,11,16,4,0,8,13,10,15,9,3,2] [] Required := by
  refine collision 2 4 9 12 27 ?_
  decide +kernel

theorem step183880 : Forces 14 118 17 [1,6,11,0,4,16,8,13,10,15,9,3,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step178704 : Forces 14 118 16 [1,6,11,0,4,0,8,13,10,15,9,3,2] [] Required := by
  refine splitGap ?_ step183878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step183879⟩, True.intro⟩, step183880⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169844 : Forces 14 118 15 [1,6,11,0,4,0,8,13,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step178701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178702⟩, True.intro⟩, step178703⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178704⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153022 : Forces 14 118 14 [1,6,11,0,4,0,8,13,10,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step169844
  decide +kernel

theorem step153023 : Forces 14 118 14 [1,6,11,0,4,0,8,0,10,13,9,3,2] [] Required := by
  refine priced 10002 [(667,p 0x2a4a0e44831468a41852082902),(1333,p 0x990838f1cc5162106),(1333,p 0x4210)] ?_
  decide +kernel

theorem step118373 : Forces 14 118 13 [1,6,11,0,4,0,8,0,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step153019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153020⟩, True.intro⟩, step153021⟩, True.intro⟩, step153022⟩, True.intro⟩, step153023⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71605 : Forces 14 118 12 [1,6,11,0,4,0,8,0,10,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step118373
  decide +kernel

theorem step71606 : Forces 14 118 12 [1,6,0,11,4,0,8,0,10,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0x294a10840631818c6)] ?_
  decide +kernel

theorem step71607 : Forces 14 118 12 [1,6,0,0,4,11,8,0,10,0,9,3,2] [] Required := by
  refine priced 4 [(1,p 0x5ca524990838b1c318818c2),(1,p 0x529421081618c6)] ?_
  decide +kernel

theorem step153024 : Forces 14 118 14 [1,6,0,0,4,0,8,11,10,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step153025 : Forces 14 118 14 [1,6,13,0,4,0,8,11,10,0,9,3,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step178705 : Forces 14 118 16 [1,6,0,13,4,0,8,11,10,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step178706 : Forces 14 118 16 [1,6,15,13,4,0,8,11,10,0,9,3,2] [] Required := by
  refine collision 1 3 7 9 21 ?_
  decide +kernel

theorem step178707 : Forces 14 118 16 [1,6,0,13,4,15,8,11,10,0,9,3,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step178708 : Forces 14 118 16 [1,6,0,13,4,0,8,11,10,15,9,3,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step169845 : Forces 14 118 15 [1,6,0,13,4,0,8,11,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step178705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178706⟩, True.intro⟩, True.intro⟩, step178707⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178708⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153026 : Forces 14 118 14 [1,6,0,13,4,0,8,11,10,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step169845
  decide +kernel

theorem step153027 : Forces 14 118 14 [1,6,0,0,4,13,8,11,10,0,9,3,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step153028 : Forces 14 118 14 [1,6,0,0,4,0,8,11,10,13,9,3,2] [] Required := by
  refine priced 10001 [(248,p 0x992628f34618828c2),(249,p 0x992628f2c518828c2),(404,p 0x890628d2c518828c2),(341,p 0x78e628b1c318818c2),(93,p 0x78c628b1c318818c2),(31,p 0x68c62891c318818c2)] ?_
  decide +kernel

theorem step118374 : Forces 14 118 13 [1,6,0,0,4,0,8,11,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step153024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step153025⟩, step153026⟩, True.intro⟩, step153027⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153028⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71608 : Forces 14 118 12 [1,6,0,0,4,0,8,11,10,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step118374
  decide +kernel

theorem step71609 : Forces 14 118 12 [1,6,0,0,4,0,8,0,10,11,9,3,2] [] Required := by
  refine priced 13 [(1,p 0x5ca41c990628f34518828c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step37925 : Forces 14 118 11 [1,6,0,0,4,0,8,0,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step71604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71605⟩, step71606⟩, True.intro⟩, step71607⟩, True.intro⟩, step71608⟩, True.intro⟩, step71609⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37926 : Forces 14 118 11 [1,6,0,0,4,0,8,0,0,10,9,3,2] [] Required := by
  refine priced 9998 [(526,p 0x1b5ca41c990628f2c518828c2),(263,p 0x1954941c890628f2c518828c2),(790,p 0x154c841c78e628b1c318818c2),(526,p 0x21081218c6)] ?_
  decide +kernel

theorem step20410 : Forces 14 118 10 [1,6,0,0,4,0,8,0,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step37920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37921⟩, step37922⟩, True.intro⟩, step37923⟩, True.intro⟩, step37924⟩, step37925⟩, step37926⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20411 : Forces 14 118 10 [1,6,0,0,4,0,0,8,0,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a990628f34518828c2),(2,p 0x1b6d529282688e628d24418820c2),(2,p 0x1b55325282278c62891c318818c2)] ?_
  decide +kernel

theorem step37927 : Forces 14 118 11 [1,6,9,0,4,0,0,8,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d9694154c831478c41852082902),(2,p 0xdb6a94941344731468841842082102),(2,p 0xdaa99294113c63142108)] ?_
  decide +kernel

theorem step37928 : Forces 14 118 11 [1,6,9,10,4,0,0,8,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a99062873103186),(2,p 0xdb6a9494134473143188),(2,p 0x6d54c94a089e318a)] ?_
  decide +kernel

theorem step71610 : Forces 14 118 12 [1,6,9,0,4,10,0,8,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step71611 : Forces 14 118 12 [1,6,9,11,4,10,0,8,0,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step118375 : Forces 14 118 13 [1,6,9,0,4,10,11,8,0,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6db2d2814938949878c41852082902),(2,p 0xdb6a94940949c68841842082102),(2,p 0x6d54c94a02108)] ?_
  decide +kernel

theorem step118376 : Forces 14 118 13 [1,6,9,12,4,10,11,8,0,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step153029 : Forces 14 118 14 [1,6,9,0,4,10,11,8,12,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c78c41852082902),(2,p 0x36d94a48a52068841842082102),(2,p 0x6ca5282108)] ?_
  decide +kernel

theorem step153030 : Forces 14 118 14 [1,6,9,13,4,10,11,8,12,0,0,3,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step153031 : Forces 14 118 14 [1,6,9,0,4,10,11,8,12,13,0,3,2] [] Required := by
  refine collision 4 7 8 10 25 ?_
  decide +kernel

theorem step153032 : Forces 14 118 14 [1,6,9,0,4,10,11,8,12,0,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step118377 : Forces 14 118 13 [1,6,9,0,4,10,11,8,12,0,0,3,2] [] Required := by
  refine splitGap ?_ step153029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153030⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153031⟩, step153032⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153033 : Forces 14 118 14 [1,6,9,0,4,10,11,8,0,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step153034 : Forces 14 118 14 [1,6,9,13,4,10,11,8,0,12,0,3,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step153035 : Forces 14 118 14 [1,6,9,0,4,10,11,8,13,12,0,3,2] [] Required := by
  refine collision 4 7 8 10 25 ?_
  decide +kernel

theorem step153036 : Forces 14 118 14 [1,6,9,0,4,10,11,8,0,12,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step118378 : Forces 14 118 13 [1,6,9,0,4,10,11,8,0,12,0,3,2] [] Required := by
  refine splitGap ?_ step153033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153034⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153035⟩, True.intro⟩, step153036⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118379 : Forces 14 118 13 [1,6,9,0,4,10,11,8,0,0,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step71612 : Forces 14 118 12 [1,6,9,0,4,10,11,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step118375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118376⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118377⟩, step118378⟩, step118379⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118380 : Forces 14 118 13 [1,6,9,0,4,10,0,8,11,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839478c41852082902),(2,p 0x36d94a48a520990730739468841842082102),(2,p 0x3652944473982108)] ?_
  decide +kernel

theorem step118381 : Forces 14 118 13 [1,6,9,12,4,10,0,8,11,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step153037 : Forces 14 118 14 [1,6,9,0,4,10,12,8,11,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c78c41852082902),(2,p 0x36d94a48a52068841842082102),(2,p 0x6ca5282108)] ?_
  decide +kernel

theorem step153038 : Forces 14 118 14 [1,6,9,13,4,10,12,8,11,0,0,3,2] [] Required := by
  refine collision 2 4 5 7 22 ?_
  decide +kernel

theorem step185916 : Forces 14 118 18 [1,6,9,0,4,10,12,8,11,13,0,3,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185917 : Forces 14 118 18 [1,6,9,17,4,10,12,8,11,13,0,3,2] [] Required := by
  refine collision 1 4 7 10 32 ?_
  decide +kernel

theorem step185918 : Forces 14 118 18 [1,6,9,0,4,10,12,8,11,13,17,3,2] [] Required := by
  refine collision 5 7 10 13 22 ?_
  decide +kernel

theorem step183881 : Forces 14 118 17 [1,6,9,0,4,10,12,8,11,13,0,3,2] [] Required := by
  refine splitGap ?_ step185916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185917⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185918⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178709 : Forces 14 118 16 [1,6,9,0,4,10,12,8,11,13,0,3,2] [] Required := by
  refine advance 0 3 ?_ step183881
  decide +kernel

theorem step169846 : Forces 14 118 15 [1,6,9,0,4,10,12,8,11,13,0,3,2] [] Required := by
  refine advance 1 3 ?_ step178709
  decide +kernel

theorem step153039 : Forces 14 118 14 [1,6,9,0,4,10,12,8,11,13,0,3,2] [] Required := by
  refine advance 4 6 ?_ step169846
  decide +kernel

theorem step153040 : Forces 14 118 14 [1,6,9,0,4,10,12,8,11,0,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step118382 : Forces 14 118 13 [1,6,9,0,4,10,12,8,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step153037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153038⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153039⟩, step153040⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153041 : Forces 14 118 14 [1,6,9,0,4,10,0,8,11,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step153042 : Forces 14 118 14 [1,6,9,13,4,10,0,8,11,12,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839439c8),(2,p 0x366ad44c839839ca),(2,p 0x356b2239cc)] ?_
  decide +kernel

theorem step153043 : Forces 14 118 14 [1,6,9,0,4,10,13,8,11,12,0,3,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step153044 : Forces 14 118 14 [1,6,9,0,4,10,0,8,11,12,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step118383 : Forces 14 118 13 [1,6,9,0,4,10,0,8,11,12,0,3,2] [] Required := by
  refine splitGap ?_ step153041 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153042⟩, True.intro⟩, True.intro⟩, step153043⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153044⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118384 : Forces 14 118 13 [1,6,9,0,4,10,0,8,11,0,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step71613 : Forces 14 118 12 [1,6,9,0,4,10,0,8,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step118380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118381⟩, True.intro⟩, True.intro⟩, step118382⟩, True.intro⟩, True.intro⟩, step118383⟩, step118384⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118385 : Forces 14 118 13 [1,6,9,0,4,10,0,8,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step118386 : Forces 14 118 13 [1,6,9,12,4,10,0,8,0,11,0,3,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step153045 : Forces 14 118 14 [1,6,9,0,4,10,12,8,0,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step153046 : Forces 14 118 14 [1,6,9,13,4,10,12,8,0,11,0,3,2] [] Required := by
  refine collision 2 4 5 7 22 ?_
  decide +kernel

theorem step185919 : Forces 14 118 18 [1,6,9,0,4,10,12,8,13,11,0,3,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step185920 : Forces 14 118 18 [1,6,9,17,4,10,12,8,13,11,0,3,2] [] Required := by
  refine collision 1 4 7 10 32 ?_
  decide +kernel

theorem step185921 : Forces 14 118 18 [1,6,9,0,4,10,12,8,13,11,17,3,2] [] Required := by
  refine collision 5 7 10 13 22 ?_
  decide +kernel

theorem step183882 : Forces 14 118 17 [1,6,9,0,4,10,12,8,13,11,0,3,2] [] Required := by
  refine splitGap ?_ step185919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step185920⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step185921⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178710 : Forces 14 118 16 [1,6,9,0,4,10,12,8,13,11,0,3,2] [] Required := by
  refine advance 0 3 ?_ step183882
  decide +kernel

theorem step169847 : Forces 14 118 15 [1,6,9,0,4,10,12,8,13,11,0,3,2] [] Required := by
  refine advance 1 3 ?_ step178710
  decide +kernel

theorem step153047 : Forces 14 118 14 [1,6,9,0,4,10,12,8,13,11,0,3,2] [] Required := by
  refine advance 4 6 ?_ step169847
  decide +kernel

theorem step153048 : Forces 14 118 14 [1,6,9,0,4,10,12,8,0,11,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step118387 : Forces 14 118 13 [1,6,9,0,4,10,12,8,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step153045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153046⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153047⟩, True.intro⟩, step153048⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153049 : Forces 14 118 14 [1,6,9,0,4,10,0,8,12,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step153050 : Forces 14 118 14 [1,6,9,13,4,10,0,8,12,11,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839439c8),(2,p 0x366ad44c839839ca),(2,p 0x356b2239cc)] ?_
  decide +kernel

theorem step153051 : Forces 14 118 14 [1,6,9,0,4,10,13,8,12,11,0,3,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step153052 : Forces 14 118 14 [1,6,9,0,4,10,0,8,12,11,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step118388 : Forces 14 118 13 [1,6,9,0,4,10,0,8,12,11,0,3,2] [] Required := by
  refine splitGap ?_ step153049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153050⟩, True.intro⟩, True.intro⟩, step153051⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153052⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118389 : Forces 14 118 13 [1,6,9,0,4,10,0,8,0,11,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step71614 : Forces 14 118 12 [1,6,9,0,4,10,0,8,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step118385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118386⟩, True.intro⟩, True.intro⟩, step118387⟩, True.intro⟩, step118388⟩, True.intro⟩, step118389⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71615 : Forces 14 118 12 [1,6,9,0,4,10,0,8,0,0,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step37929 : Forces 14 118 11 [1,6,9,0,4,10,0,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step71610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step71611⟩, True.intro⟩, True.intro⟩, step71612⟩, True.intro⟩, step71613⟩, step71614⟩, step71615⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71616 : Forces 14 118 12 [1,6,9,0,4,0,10,8,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step71617 : Forces 14 118 12 [1,6,9,11,4,0,10,8,0,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step71618 : Forces 14 118 12 [1,6,9,0,4,11,10,8,0,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step118390 : Forces 14 118 13 [1,6,9,0,4,0,10,8,11,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step118391 : Forces 14 118 13 [1,6,9,12,4,0,10,8,11,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step118392 : Forces 14 118 13 [1,6,9,0,4,12,10,8,11,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step153053 : Forces 14 118 14 [1,6,9,0,4,0,10,8,11,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step153054 : Forces 14 118 14 [1,6,9,13,4,0,10,8,11,12,0,3,2] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step153055 : Forces 14 118 14 [1,6,9,0,4,13,10,8,11,12,0,3,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step153056 : Forces 14 118 14 [1,6,9,0,4,0,10,8,11,12,13,3,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step118393 : Forces 14 118 13 [1,6,9,0,4,0,10,8,11,12,0,3,2] [] Required := by
  refine splitGap ?_ step153053 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153054⟩, True.intro⟩, step153055⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153056⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118394 : Forces 14 118 13 [1,6,9,0,4,0,10,8,11,0,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step71619 : Forces 14 118 12 [1,6,9,0,4,0,10,8,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step118390 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118391⟩, True.intro⟩, step118392⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118393⟩, step118394⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118395 : Forces 14 118 13 [1,6,9,0,4,0,10,8,0,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step118396 : Forces 14 118 13 [1,6,9,12,4,0,10,8,0,11,0,3,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step118397 : Forces 14 118 13 [1,6,9,0,4,12,10,8,0,11,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step153057 : Forces 14 118 14 [1,6,9,0,4,0,10,8,12,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step153058 : Forces 14 118 14 [1,6,9,13,4,0,10,8,12,11,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a099062873103186),(2,p 0x366ad44473143188),(2,p 0x356b1e318a)] ?_
  decide +kernel

theorem step153059 : Forces 14 118 14 [1,6,9,0,4,13,10,8,12,11,0,3,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step153060 : Forces 14 118 14 [1,6,9,0,4,0,10,8,12,11,13,3,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step118398 : Forces 14 118 13 [1,6,9,0,4,0,10,8,12,11,0,3,2] [] Required := by
  refine splitGap ?_ step153057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153058⟩, True.intro⟩, step153059⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153060⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118399 : Forces 14 118 13 [1,6,9,0,4,0,10,8,0,11,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step71620 : Forces 14 118 12 [1,6,9,0,4,0,10,8,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step118395 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118396⟩, True.intro⟩, step118397⟩, True.intro⟩, True.intro⟩, step118398⟩, True.intro⟩, step118399⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71621 : Forces 14 118 12 [1,6,9,0,4,0,10,8,0,0,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step37930 : Forces 14 118 11 [1,6,9,0,4,0,10,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step71616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step71617⟩, True.intro⟩, step71618⟩, True.intro⟩, True.intro⟩, step71619⟩, step71620⟩, step71621⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71622 : Forces 14 118 12 [1,6,9,0,4,0,0,8,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c831478c41852082902),(2,p 0x6db294914a41344731468841842082102),(2,p 0xd94a5113c63142108)] ?_
  decide +kernel

theorem step71623 : Forces 14 118 12 [1,6,9,11,4,0,0,8,10,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step71624 : Forces 14 118 12 [1,6,9,0,4,11,0,8,10,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step118400 : Forces 14 118 13 [1,6,9,0,4,0,11,8,10,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step118401 : Forces 14 118 13 [1,6,9,12,4,0,11,8,10,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step118402 : Forces 14 118 13 [1,6,9,0,4,12,11,8,10,0,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step153061 : Forces 14 118 14 [1,6,9,0,4,0,11,8,10,12,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step153062 : Forces 14 118 14 [1,6,9,13,4,0,11,8,10,12,0,3,2] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step169848 : Forces 14 118 15 [1,6,9,0,4,13,11,8,10,12,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step169849 : Forces 14 118 15 [1,6,9,14,4,13,11,8,10,12,0,3,2] [] Required := by
  refine collision 0 4 7 10 30 ?_
  decide +kernel

theorem step169850 : Forces 14 118 15 [1,6,9,0,4,13,11,8,10,12,14,3,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step153063 : Forces 14 118 14 [1,6,9,0,4,13,11,8,10,12,0,3,2] [] Required := by
  refine splitGap ?_ step169848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169849⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169850⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153064 : Forces 14 118 14 [1,6,9,0,4,0,11,8,10,12,13,3,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step118403 : Forces 14 118 13 [1,6,9,0,4,0,11,8,10,12,0,3,2] [] Required := by
  refine splitGap ?_ step153061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153062⟩, True.intro⟩, step153063⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153064⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118404 : Forces 14 118 13 [1,6,9,0,4,0,11,8,10,0,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step71625 : Forces 14 118 12 [1,6,9,0,4,0,11,8,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step118400 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118401⟩, True.intro⟩, step118402⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118403⟩, step118404⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118405 : Forces 14 118 13 [1,6,9,0,4,0,0,8,10,11,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4154c831478c41852082902),(2,p 0xd9ab51344731468841842082102),(2,p 0x1ab5913c63142108)] ?_
  decide +kernel

theorem step118406 : Forces 14 118 13 [1,6,9,12,4,0,0,8,10,11,0,3,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step118407 : Forces 14 118 13 [1,6,9,0,4,12,0,8,10,11,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step153065 : Forces 14 118 14 [1,6,9,0,4,0,12,8,10,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step153066 : Forces 14 118 14 [1,6,9,13,4,0,12,8,10,11,0,3,2] [] Required := by
  refine collision 0 4 7 10 29 ?_
  decide +kernel

theorem step153067 : Forces 14 118 14 [1,6,9,0,4,13,12,8,10,11,0,3,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step153068 : Forces 14 118 14 [1,6,9,0,4,0,12,8,10,11,13,3,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step118408 : Forces 14 118 13 [1,6,9,0,4,0,12,8,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step153065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153066⟩, True.intro⟩, step153067⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153068⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118409 : Forces 14 118 13 [1,6,9,0,4,0,0,8,10,11,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step71626 : Forces 14 118 12 [1,6,9,0,4,0,0,8,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step118405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118406⟩, True.intro⟩, step118407⟩, step118408⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118409⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71627 : Forces 14 118 12 [1,6,9,0,4,0,0,8,10,0,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step37931 : Forces 14 118 11 [1,6,9,0,4,0,0,8,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step71622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step71623⟩, True.intro⟩, step71624⟩, step71625⟩, True.intro⟩, True.intro⟩, step71626⟩, step71627⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71628 : Forces 14 118 12 [1,6,9,0,4,0,0,8,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step71629 : Forces 14 118 12 [1,6,9,11,4,0,0,8,0,10,0,3,2] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step71630 : Forces 14 118 12 [1,6,9,0,4,11,0,8,0,10,0,3,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step118410 : Forces 14 118 13 [1,6,9,0,4,0,11,8,0,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step118411 : Forces 14 118 13 [1,6,9,12,4,0,11,8,0,10,0,3,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step118412 : Forces 14 118 13 [1,6,9,0,4,12,11,8,0,10,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step153069 : Forces 14 118 14 [1,6,9,0,4,0,11,8,12,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step153070 : Forces 14 118 14 [1,6,9,13,4,0,11,8,12,10,0,3,2] [] Required := by
  refine collision 2 4 8 10 22 ?_
  decide +kernel

theorem step169851 : Forces 14 118 15 [1,6,9,0,4,13,11,8,12,10,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step169852 : Forces 14 118 15 [1,6,9,14,4,13,11,8,12,10,0,3,2] [] Required := by
  refine collision 0 4 7 10 30 ?_
  decide +kernel

theorem step169853 : Forces 14 118 15 [1,6,9,0,4,13,11,8,12,10,14,3,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step153071 : Forces 14 118 14 [1,6,9,0,4,13,11,8,12,10,0,3,2] [] Required := by
  refine splitGap ?_ step169851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169852⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169853⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153072 : Forces 14 118 14 [1,6,9,0,4,0,11,8,12,10,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step118413 : Forces 14 118 13 [1,6,9,0,4,0,11,8,12,10,0,3,2] [] Required := by
  refine splitGap ?_ step153069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153070⟩, True.intro⟩, step153071⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153072⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118414 : Forces 14 118 13 [1,6,9,0,4,0,11,8,0,10,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step71631 : Forces 14 118 12 [1,6,9,0,4,0,11,8,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step118410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118411⟩, True.intro⟩, step118412⟩, True.intro⟩, True.intro⟩, step118413⟩, True.intro⟩, step118414⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118415 : Forces 14 118 13 [1,6,9,0,4,0,0,8,11,10,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b4154c831478c41852082902),(2,p 0xd9ab51344731468841842082102),(2,p 0x1ab5913c63142108)] ?_
  decide +kernel

theorem step118416 : Forces 14 118 13 [1,6,9,12,4,0,0,8,11,10,0,3,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step118417 : Forces 14 118 13 [1,6,9,0,4,12,0,8,11,10,0,3,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step153073 : Forces 14 118 14 [1,6,9,0,4,0,12,8,11,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step153074 : Forces 14 118 14 [1,6,9,13,4,0,12,8,11,10,0,3,2] [] Required := by
  refine collision 0 4 7 10 29 ?_
  decide +kernel

theorem step153075 : Forces 14 118 14 [1,6,9,0,4,13,12,8,11,10,0,3,2] [] Required := by
  refine collision 4 7 7 10 29 ?_
  decide +kernel

theorem step153076 : Forces 14 118 14 [1,6,9,0,4,0,12,8,11,10,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step118418 : Forces 14 118 13 [1,6,9,0,4,0,12,8,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step153073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153074⟩, True.intro⟩, step153075⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153076⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118419 : Forces 14 118 13 [1,6,9,0,4,0,0,8,11,10,12,3,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step71632 : Forces 14 118 12 [1,6,9,0,4,0,0,8,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step118415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118416⟩, True.intro⟩, step118417⟩, step118418⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118419⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71633 : Forces 14 118 12 [1,6,9,0,4,0,0,8,0,10,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step37932 : Forces 14 118 11 [1,6,9,0,4,0,0,8,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step71628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step71629⟩, True.intro⟩, step71630⟩, step71631⟩, True.intro⟩, step71632⟩, True.intro⟩, step71633⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37933 : Forces 14 118 11 [1,6,9,0,4,0,0,8,0,0,10,3,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step20412 : Forces 14 118 10 [1,6,9,0,4,0,0,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step37927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step37928⟩, True.intro⟩, step37929⟩, step37930⟩, True.intro⟩, step37931⟩, step37932⟩, step37933⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37934 : Forces 14 118 11 [1,6,0,9,4,0,0,8,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d9694154c8314398834518828c2),(2,p 0xdb6a949413447314318824418820c2),(2,p 0x6d54c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step37935 : Forces 14 118 11 [1,6,10,9,4,0,0,8,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b6db2d282a99062873103186),(2,p 0xdb6a9494134473143188),(2,p 0x6d54c94a089e318a)] ?_
  decide +kernel

theorem step37936 : Forces 14 118 11 [1,6,0,9,4,10,0,8,0,0,0,3,2] [] Required := by
  refine priced 10003 [(179,p 0x6db6cd4a0a92730939441c834618830c2),(357,p 0x6db6cb4a0a92730839441c834618830c2),(357,p 0x6db6ca4a0992730839441c834518828c2),(357,p 0x1b5494a439ce)] ?_
  decide +kernel

theorem step71634 : Forces 14 118 12 [1,6,0,9,4,0,10,8,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398834518828c2),(2,p 0x6db54a4a04a4e447314318824418820c2),(2,p 0x1b55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step71635 : Forces 14 118 12 [1,6,11,9,4,0,10,8,0,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step71636 : Forces 14 118 12 [1,6,0,9,4,11,10,8,0,0,0,3,2] [] Required := by
  refine priced 40 [(3,p 0xdb6d96940a49c4a4c34518828c2),(1,p 0xdb6b94940949c4a4c34518828c2)] ?_
  decide +kernel

theorem step118420 : Forces 14 118 13 [1,6,0,9,4,0,10,8,11,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step118421 : Forces 14 118 13 [1,6,12,9,4,0,10,8,11,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step118422 : Forces 14 118 13 [1,6,0,9,4,12,10,8,11,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step118423 : Forces 14 118 13 [1,6,0,9,4,0,10,8,11,12,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c8314398834518828c2)] ?_
  decide +kernel

theorem step169854 : Forces 14 118 15 [1,6,0,9,4,0,10,8,11,0,12,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step169855 : Forces 14 118 15 [1,6,14,9,4,0,10,8,11,0,12,3,2] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step169856 : Forces 14 118 15 [1,6,0,9,4,14,10,8,11,0,12,3,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step169857 : Forces 14 118 15 [1,6,0,9,4,0,10,8,11,14,12,3,2] [] Required := by
  refine collision 6 9 9 12 29 ?_
  decide +kernel

theorem step153077 : Forces 14 118 14 [1,6,0,9,4,0,10,8,11,0,12,3,2] [] Required := by
  refine splitGap ?_ step169854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169855⟩, True.intro⟩, True.intro⟩, step169856⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169857⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118424 : Forces 14 118 13 [1,6,0,9,4,0,10,8,11,0,12,3,2] [] Required := by
  refine advance 3 5 ?_ step153077
  decide +kernel

theorem step71637 : Forces 14 118 12 [1,6,0,9,4,0,10,8,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step118420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118421⟩, True.intro⟩, True.intro⟩, step118422⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118423⟩, step118424⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71638 : Forces 14 118 12 [1,6,0,9,4,0,10,8,0,11,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x366ad46ca4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step118425 : Forces 14 118 13 [1,6,0,9,4,0,10,8,0,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step118426 : Forces 14 118 13 [1,6,12,9,4,0,10,8,0,0,11,3,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step118427 : Forces 14 118 13 [1,6,0,9,4,12,10,8,0,0,11,3,2] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step178711 : Forces 14 118 16 [1,6,0,9,4,0,10,8,12,0,11,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step178712 : Forces 14 118 16 [1,6,15,9,4,0,10,8,12,0,11,3,2] [] Required := by
  refine collision 1 4 6 9 30 ?_
  decide +kernel

theorem step178713 : Forces 14 118 16 [1,6,0,9,4,15,10,8,12,0,11,3,2] [] Required := by
  refine priced 1 [(1,p 0xa52818c6)] ?_
  decide +kernel

theorem step178714 : Forces 14 118 16 [1,6,0,9,4,0,10,8,12,15,11,3,2] [] Required := by
  refine priced 28 [(1,p 0x4c9314418834518828c2),(2,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step169858 : Forces 14 118 15 [1,6,0,9,4,0,10,8,12,0,11,3,2] [] Required := by
  refine splitGap ?_ step178711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178712⟩, True.intro⟩, True.intro⟩, step178713⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178714⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153078 : Forces 14 118 14 [1,6,0,9,4,0,10,8,12,0,11,3,2] [] Required := by
  refine advance 10 12 ?_ step169858
  decide +kernel

theorem step118428 : Forces 14 118 13 [1,6,0,9,4,0,10,8,12,0,11,3,2] [] Required := by
  refine advance 3 5 ?_ step153078
  decide +kernel

theorem step118429 : Forces 14 118 13 [1,6,0,9,4,0,10,8,0,12,11,3,2] [] Required := by
  refine priced 20 [(1,p 0x6cb4a0524e44831439882c518828c2),(1,p 0x6ca4a04a4e44831439882c518828c2),(2,p 0x4a5234631418c6)] ?_
  decide +kernel

theorem step71639 : Forces 14 118 12 [1,6,0,9,4,0,10,8,0,0,11,3,2] [] Required := by
  refine splitGap ?_ step118425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118426⟩, True.intro⟩, True.intro⟩, step118427⟩, True.intro⟩, True.intro⟩, step118428⟩, step118429⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37937 : Forces 14 118 11 [1,6,0,9,4,0,10,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step71634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71635⟩, True.intro⟩, True.intro⟩, step71636⟩, True.intro⟩, True.intro⟩, step71637⟩, step71638⟩, step71639⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71640 : Forces 14 118 12 [1,6,0,9,4,0,0,8,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c8314398834518828c2),(2,p 0x6db294914a413447314318824418820c2),(2,p 0x6ca52889e318a1c318818c2)] ?_
  decide +kernel

theorem step71641 : Forces 14 118 12 [1,6,11,9,4,0,0,8,10,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step71642 : Forces 14 118 12 [1,6,0,9,4,11,0,8,10,0,0,3,2] [] Required := by
  refine priced 10004 [(435,p 0x36d9aa48d520a92730939449c834618830c2),(217,p 0x36d9aa48b520a92730839441c834618830c2),(218,p 0x36d9aa48a520992730839439c834518828c2)] ?_
  decide +kernel

theorem step118430 : Forces 14 118 13 [1,6,0,9,4,0,11,8,10,0,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step118431 : Forces 14 118 13 [1,6,12,9,4,0,11,8,10,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step118432 : Forces 14 118 13 [1,6,0,9,4,12,11,8,10,0,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x36d9aa48d520528e3c618830c2)] ?_
  decide +kernel

theorem step118433 : Forces 14 118 13 [1,6,0,9,4,0,11,8,10,12,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c8314398834518828c2)] ?_
  decide +kernel

theorem step169859 : Forces 14 118 15 [1,6,0,9,4,0,11,8,10,0,12,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step169860 : Forces 14 118 15 [1,6,14,9,4,0,11,8,10,0,12,3,2] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step169861 : Forces 14 118 15 [1,6,0,9,4,14,11,8,10,0,12,3,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step169862 : Forces 14 118 15 [1,6,0,9,4,0,11,8,10,14,12,3,2] [] Required := by
  refine collision 6 9 9 12 29 ?_
  decide +kernel

theorem step153079 : Forces 14 118 14 [1,6,0,9,4,0,11,8,10,0,12,3,2] [] Required := by
  refine splitGap ?_ step169859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169860⟩, True.intro⟩, True.intro⟩, step169861⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169862⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118434 : Forces 14 118 13 [1,6,0,9,4,0,11,8,10,0,12,3,2] [] Required := by
  refine advance 3 5 ?_ step153079
  decide +kernel

theorem step71643 : Forces 14 118 12 [1,6,0,9,4,0,11,8,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step118430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118431⟩, True.intro⟩, True.intro⟩, step118432⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118433⟩, step118434⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71644 : Forces 14 118 12 [1,6,0,9,4,0,0,8,10,11,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c8314398834518828c2)] ?_
  decide +kernel

theorem step118435 : Forces 14 118 13 [1,6,0,9,4,0,0,8,10,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a4154c8314398834518828c2),(2,p 0x1b294914a413447314318824418820c2),(2,p 0xa52889e318a1c318818c2)] ?_
  decide +kernel

theorem step118436 : Forces 14 118 13 [1,6,12,9,4,0,0,8,10,0,11,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step118437 : Forces 14 118 13 [1,6,0,9,4,12,0,8,10,0,11,3,2] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step178715 : Forces 14 118 16 [1,6,0,9,4,0,12,8,10,0,11,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step178716 : Forces 14 118 16 [1,6,15,9,4,0,12,8,10,0,11,3,2] [] Required := by
  refine collision 1 4 6 9 30 ?_
  decide +kernel

theorem step178717 : Forces 14 118 16 [1,6,0,9,4,15,12,8,10,0,11,3,2] [] Required := by
  refine priced 1 [(1,p 0xa52818c6)] ?_
  decide +kernel

theorem step178718 : Forces 14 118 16 [1,6,0,9,4,0,12,8,10,15,11,3,2] [] Required := by
  refine priced 28 [(1,p 0x4c9314418834518828c2),(2,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step169863 : Forces 14 118 15 [1,6,0,9,4,0,12,8,10,0,11,3,2] [] Required := by
  refine splitGap ?_ step178715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178716⟩, True.intro⟩, True.intro⟩, step178717⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178718⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153080 : Forces 14 118 14 [1,6,0,9,4,0,12,8,10,0,11,3,2] [] Required := by
  refine advance 10 12 ?_ step169863
  decide +kernel

theorem step118438 : Forces 14 118 13 [1,6,0,9,4,0,12,8,10,0,11,3,2] [] Required := by
  refine advance 3 5 ?_ step153080
  decide +kernel

theorem step118439 : Forces 14 118 13 [1,6,0,9,4,0,0,8,10,12,11,3,2] [] Required := by
  refine priced 58 [(4,p 0x154c8314398834518828c2),(2,p 0x13447314318824418820c2),(2,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step71645 : Forces 14 118 12 [1,6,0,9,4,0,0,8,10,0,11,3,2] [] Required := by
  refine splitGap ?_ step118435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118436⟩, True.intro⟩, True.intro⟩, step118437⟩, step118438⟩, True.intro⟩, True.intro⟩, step118439⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37938 : Forces 14 118 11 [1,6,0,9,4,0,0,8,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step71640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71641⟩, True.intro⟩, True.intro⟩, step71642⟩, step71643⟩, True.intro⟩, True.intro⟩, step71644⟩, step71645⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37939 : Forces 14 118 11 [1,6,0,9,4,0,0,8,0,10,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0x6cd5a8d9694154c8314418834518828c2),(527,p 0x6cd5a8d94941344831439882c518828c2)] ?_
  decide +kernel

theorem step37940 : Forces 14 118 11 [1,6,0,9,4,0,0,8,0,0,10,3,2] [] Required := by
  refine collision 3 5 10 12 13 ?_
  decide +kernel

theorem step20413 : Forces 14 118 10 [1,6,0,9,4,0,0,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step37934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37935⟩, True.intro⟩, True.intro⟩, step37936⟩, step37937⟩, True.intro⟩, step37938⟩, step37939⟩, step37940⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
