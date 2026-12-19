import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step87658 : Forces 13 101 10 [1,7,0,0,4,6,0,0,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x65965324e610728f2c518828c2),(1,p 0x6594d320e60e728d24418820c2),(1,p 0x329a688e730b1c318818c2)] ?_
  decide +kernel

theorem step228387 : Forces 13 101 12 [1,7,9,0,4,6,0,0,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x32cb2992730839478a41852082902),(1,p 0x32ca6990730739468841842082102),(1,p 0x194d34473982908)] ?_
  decide +kernel

theorem step228388 : Forces 13 101 12 [1,7,9,11,4,6,0,0,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c8),(1,p 0x196534c839839ca),(1,p 0xca69a239cc)] ?_
  decide +kernel

theorem step228389 : Forces 13 101 12 [1,7,9,0,4,6,11,0,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step321905 : Forces 13 101 13 [1,7,9,0,4,6,0,11,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step321906 : Forces 13 101 13 [1,7,9,12,4,6,0,11,0,0,3,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step389567 : Forces 13 101 14 [1,7,9,0,4,6,12,11,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step389568 : Forces 13 101 14 [1,7,9,13,4,6,12,11,0,0,3,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step425692 : Forces 13 101 15 [1,7,9,0,4,6,12,11,13,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step425693 : Forces 13 101 15 [1,7,9,14,4,6,12,11,13,0,3,2] [] Required := by
  refine collision 3 6 7 9 24 ?_
  decide +kernel

theorem step425694 : Forces 13 101 15 [1,7,9,0,4,6,12,11,13,14,3,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step389569 : Forces 13 101 14 [1,7,9,0,4,6,12,11,13,0,3,2] [] Required := by
  refine splitGap ?_ step425692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step425693⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425694⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389570 : Forces 13 101 14 [1,7,9,0,4,6,12,11,0,13,3,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step321907 : Forces 13 101 13 [1,7,9,0,4,6,12,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step389567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step389568⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389569⟩, step389570⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389571 : Forces 13 101 14 [1,7,9,0,4,6,0,11,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step389572 : Forces 13 101 14 [1,7,9,13,4,6,0,11,12,0,3,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step389573 : Forces 13 101 14 [1,7,9,0,4,6,13,11,12,0,3,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step389574 : Forces 13 101 14 [1,7,9,0,4,6,0,11,12,13,3,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step321908 : Forces 13 101 13 [1,7,9,0,4,6,0,11,12,0,3,2] [] Required := by
  refine splitGap ?_ step389571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step389572⟩, True.intro⟩, True.intro⟩, step389573⟩, True.intro⟩, True.intro⟩, step389574⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321909 : Forces 13 101 13 [1,7,9,0,4,6,0,11,0,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step228390 : Forces 13 101 12 [1,7,9,0,4,6,0,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step321905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step321906⟩, True.intro⟩, True.intro⟩, step321907⟩, True.intro⟩, step321908⟩, step321909⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321910 : Forces 13 101 13 [1,7,9,0,4,6,0,0,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step321911 : Forces 13 101 13 [1,7,9,12,4,6,0,0,11,0,3,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step389575 : Forces 13 101 14 [1,7,9,0,4,6,12,0,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step389576 : Forces 13 101 14 [1,7,9,13,4,6,12,0,11,0,3,2] [] Required := by
  refine collision 2 4 4 7 22 ?_
  decide +kernel

theorem step425695 : Forces 13 101 15 [1,7,9,0,4,6,12,13,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step425696 : Forces 13 101 15 [1,7,9,14,4,6,12,13,11,0,3,2] [] Required := by
  refine collision 3 6 7 9 24 ?_
  decide +kernel

theorem step425697 : Forces 13 101 15 [1,7,9,0,4,6,12,13,11,14,3,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step389577 : Forces 13 101 14 [1,7,9,0,4,6,12,13,11,0,3,2] [] Required := by
  refine splitGap ?_ step425695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step425696⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425697⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389578 : Forces 13 101 14 [1,7,9,0,4,6,12,0,11,13,3,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step321912 : Forces 13 101 13 [1,7,9,0,4,6,12,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step389575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step389576⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389577⟩, True.intro⟩, step389578⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389579 : Forces 13 101 14 [1,7,9,0,4,6,0,12,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step389580 : Forces 13 101 14 [1,7,9,13,4,6,0,12,11,0,3,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step389581 : Forces 13 101 14 [1,7,9,0,4,6,13,12,11,0,3,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step389582 : Forces 13 101 14 [1,7,9,0,4,6,0,12,11,13,3,2] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step321913 : Forces 13 101 13 [1,7,9,0,4,6,0,12,11,0,3,2] [] Required := by
  refine splitGap ?_ step389579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step389580⟩, True.intro⟩, True.intro⟩, step389581⟩, True.intro⟩, True.intro⟩, step389582⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321914 : Forces 13 101 13 [1,7,9,0,4,6,0,0,11,12,3,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step228391 : Forces 13 101 12 [1,7,9,0,4,6,0,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step321910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step321911⟩, True.intro⟩, True.intro⟩, step321912⟩, step321913⟩, True.intro⟩, step321914⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228392 : Forces 13 101 12 [1,7,9,0,4,6,0,0,0,11,3,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step149749 : Forces 13 101 11 [1,7,9,0,4,6,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step228387 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step228388⟩, True.intro⟩, True.intro⟩, step228389⟩, step228390⟩, step228391⟩, step228392⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87659 : Forces 13 101 10 [1,7,9,0,4,6,0,0,0,0,3,2] [] Required := by
  refine advance 4 6 ?_ step149749
  decide +kernel

theorem step228393 : Forces 13 101 12 [1,7,0,9,4,6,0,0,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x32cb2992730839439c82c518828c2),(1,p 0x196534c839839ca24418820c2),(1,p 0xca69a239cc1c318818c2)] ?_
  decide +kernel

theorem step228394 : Forces 13 101 12 [1,7,11,9,4,6,0,0,0,0,3,2] [] Required := by
  refine collision 0 3 3 6 19 ?_
  decide +kernel

theorem step228395 : Forces 13 101 12 [1,7,0,9,4,6,11,0,0,0,3,2] [] Required := by
  refine priced 9999 [(833,p 0xcb29928388418420a34518828c2),(1667,p 0x194c842018c6),(3333,p 0x264210)] ?_
  decide +kernel

theorem step228396 : Forces 13 101 12 [1,7,0,9,4,6,0,11,0,0,3,2] [] Required := by
  refine priced 9998 [(769,p 0x1964c4a0992730839441c834618830c2),(769,p 0xb92948739c18c6),(1539,p 0x5494a439ce)] ?_
  decide +kernel

theorem step321915 : Forces 13 101 13 [1,7,0,9,4,6,0,0,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step321916 : Forces 13 101 13 [1,7,12,9,4,6,0,0,11,0,3,2] [] Required := by
  refine collision 1 3 3 6 19 ?_
  decide +kernel

theorem step425698 : Forces 13 101 15 [1,7,0,9,4,6,12,0,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step425699 : Forces 13 101 15 [1,7,14,9,4,6,12,0,11,0,3,2] [] Required := by
  refine collision 0 3 4 7 22 ?_
  decide +kernel

theorem step425700 : Forces 13 101 15 [1,7,0,9,4,6,12,14,11,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x64c52462903c618830c2)] ?_
  decide +kernel

theorem step425701 : Forces 13 101 15 [1,7,0,9,4,6,12,0,11,14,3,2] [] Required := by
  refine collision 3 6 9 12 19 ?_
  decide +kernel

theorem step389583 : Forces 13 101 14 [1,7,0,9,4,6,12,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step425698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425699⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425700⟩, True.intro⟩, step425701⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321917 : Forces 13 101 13 [1,7,0,9,4,6,12,0,11,0,3,2] [] Required := by
  refine advance 3 5 ?_ step389583
  decide +kernel

theorem step321918 : Forces 13 101 13 [1,7,0,9,4,6,0,12,11,0,3,2] [] Required := by
  refine priced 9997 [(833,p 0xc98a48c520992730839439c834618830c2),(2500,p 0xa52839ce)] ?_
  decide +kernel

theorem step321919 : Forces 13 101 13 [1,7,0,9,4,6,0,0,11,12,3,2] [] Required := by
  refine priced 9998 [(833,p 0x32990730839439c834518828c2),(1667,p 0x113c739818c6)] ?_
  decide +kernel

theorem step228397 : Forces 13 101 12 [1,7,0,9,4,6,0,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step321915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321916⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321917⟩, step321918⟩, True.intro⟩, step321919⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228398 : Forces 13 101 12 [1,7,0,9,4,6,0,0,0,11,3,2] [] Required := by
  refine priced 2 [(1,p 0x1344739c20c6),(1,p 0x9a239ce)] ?_
  decide +kernel

theorem step149750 : Forces 13 101 11 [1,7,0,9,4,6,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step228393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step228394⟩, True.intro⟩, True.intro⟩, True.intro⟩, step228395⟩, step228396⟩, step228397⟩, step228398⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87660 : Forces 13 101 10 [1,7,0,9,4,6,0,0,0,0,3,2] [] Required := by
  refine advance 4 6 ?_ step149750
  decide +kernel

theorem step228399 : Forces 13 101 12 [1,7,0,0,4,6,9,0,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step228400 : Forces 13 101 12 [1,7,11,0,4,6,9,0,0,0,3,2] [] Required := by
  refine collision 0 3 4 7 19 ?_
  decide +kernel

theorem step228401 : Forces 13 101 12 [1,7,0,11,4,6,9,0,0,0,3,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step321920 : Forces 13 101 13 [1,7,0,0,4,6,9,11,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step321921 : Forces 13 101 13 [1,7,12,0,4,6,9,11,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step389584 : Forces 13 101 14 [1,7,0,12,4,6,9,11,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step389585 : Forces 13 101 14 [1,7,13,12,4,6,9,11,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step425702 : Forces 13 101 15 [1,7,0,12,4,6,9,11,13,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step425703 : Forces 13 101 15 [1,7,14,12,4,6,9,11,13,0,3,2] [] Required := by
  refine collision 1 4 6 9 33 ?_
  decide +kernel

theorem step425704 : Forces 13 101 15 [1,7,0,12,4,6,9,11,13,14,3,2] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step389586 : Forces 13 101 14 [1,7,0,12,4,6,9,11,13,0,3,2] [] Required := by
  refine splitGap ?_ step425702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425703⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425704⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389587 : Forces 13 101 14 [1,7,0,12,4,6,9,11,0,13,3,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step321922 : Forces 13 101 13 [1,7,0,12,4,6,9,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step389584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389585⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389586⟩, step389587⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389588 : Forces 13 101 14 [1,7,0,0,4,6,9,11,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step389589 : Forces 13 101 14 [1,7,13,0,4,6,9,11,12,0,3,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step389590 : Forces 13 101 14 [1,7,0,13,4,6,9,11,12,0,3,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step389591 : Forces 13 101 14 [1,7,0,0,4,6,9,11,12,13,3,2] [] Required := by
  refine collision 4 8 8 12 30 ?_
  decide +kernel

theorem step321923 : Forces 13 101 13 [1,7,0,0,4,6,9,11,12,0,3,2] [] Required := by
  refine splitGap ?_ step389588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389589⟩, step389590⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389591⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321924 : Forces 13 101 13 [1,7,0,0,4,6,9,11,0,12,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step228402 : Forces 13 101 12 [1,7,0,0,4,6,9,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step321920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321921⟩, step321922⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321923⟩, step321924⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321925 : Forces 13 101 13 [1,7,0,0,4,6,9,0,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step321926 : Forces 13 101 13 [1,7,12,0,4,6,9,0,11,0,3,2] [] Required := by
  refine collision 1 3 4 7 19 ?_
  decide +kernel

theorem step389592 : Forces 13 101 14 [1,7,0,12,4,6,9,0,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step389593 : Forces 13 101 14 [1,7,13,12,4,6,9,0,11,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x64c5249928388418420a)] ?_
  decide +kernel

theorem step389594 : Forces 13 101 14 [1,7,0,12,4,6,9,13,11,0,3,2] [] Required := by
  refine collision 3 6 6 8 22 ?_
  decide +kernel

theorem step389595 : Forces 13 101 14 [1,7,0,12,4,6,9,0,11,13,3,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step321927 : Forces 13 101 13 [1,7,0,12,4,6,9,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step389592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389593⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389594⟩, True.intro⟩, step389595⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389596 : Forces 13 101 14 [1,7,0,0,4,6,9,12,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step389597 : Forces 13 101 14 [1,7,13,0,4,6,9,12,11,0,3,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step389598 : Forces 13 101 14 [1,7,0,13,4,6,9,12,11,0,3,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step389599 : Forces 13 101 14 [1,7,0,0,4,6,9,12,11,13,3,2] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step321928 : Forces 13 101 13 [1,7,0,0,4,6,9,12,11,0,3,2] [] Required := by
  refine splitGap ?_ step389596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389597⟩, step389598⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389599⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321929 : Forces 13 101 13 [1,7,0,0,4,6,9,0,11,12,3,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step228403 : Forces 13 101 12 [1,7,0,0,4,6,9,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step321925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321926⟩, step321927⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321928⟩, True.intro⟩, step321929⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228404 : Forces 13 101 12 [1,7,0,0,4,6,9,0,0,11,3,2] [] Required := by
  refine priced 4 [(1,p 0x26990838b1c318818c2),(1,p 0x1321081618c6)] ?_
  decide +kernel

theorem step149751 : Forces 13 101 11 [1,7,0,0,4,6,9,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step228399 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step228400⟩, step228401⟩, True.intro⟩, True.intro⟩, True.intro⟩, step228402⟩, step228403⟩, step228404⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87661 : Forces 13 101 10 [1,7,0,0,4,6,9,0,0,0,3,2] [] Required := by
  refine advance 4 6 ?_ step149751
  decide +kernel

theorem step228405 : Forces 13 101 12 [1,7,0,0,4,6,0,9,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step321930 : Forces 13 101 13 [1,7,11,0,4,6,0,9,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step321931 : Forces 13 101 13 [1,7,11,12,4,6,0,9,0,0,3,2] [] Required := by
  refine priced 8 [(1,p 0x1964b4a0990730839439c8)] ?_
  decide +kernel

theorem step321932 : Forces 13 101 13 [1,7,11,0,4,6,12,9,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step389600 : Forces 13 101 14 [1,7,11,0,4,6,0,9,12,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step389601 : Forces 13 101 14 [1,7,11,13,4,6,0,9,12,0,3,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step389602 : Forces 13 101 14 [1,7,11,0,4,6,13,9,12,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step389603 : Forces 13 101 14 [1,7,11,0,4,6,0,9,12,13,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step321933 : Forces 13 101 13 [1,7,11,0,4,6,0,9,12,0,3,2] [] Required := by
  refine splitGap ?_ step389600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step389601⟩, True.intro⟩, True.intro⟩, step389602⟩, True.intro⟩, True.intro⟩, step389603⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389604 : Forces 13 101 14 [1,7,11,0,4,6,0,9,0,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step389605 : Forces 13 101 14 [1,7,11,13,4,6,0,9,0,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step389606 : Forces 13 101 14 [1,7,11,0,4,6,13,9,0,12,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step425705 : Forces 13 101 15 [1,7,11,0,4,6,0,9,13,12,3,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step425706 : Forces 13 101 15 [1,7,11,14,4,6,0,9,13,12,3,2] [] Required := by
  refine collision 2 4 8 10 25 ?_
  decide +kernel

theorem step448566 : Forces 13 101 17 [1,7,11,0,4,6,14,9,13,12,3,2] [16] Required := by
  refine priced 18 [(1,p 0x78a41852082902),(1,p 0x68841842082102),(1,p 0x2908)] ?_
  decide +kernel

theorem step448567 : Forces 13 101 17 [1,7,11,16,4,6,14,9,13,12,3,2] [] Required := by
  refine collision 0 5 7 12 39 ?_
  decide +kernel

theorem step442023 : Forces 13 101 16 [1,7,11,0,4,6,14,9,13,12,3,2] [] Required := by
  refine splitGap ?_ step448566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step448567⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step425707 : Forces 13 101 15 [1,7,11,0,4,6,14,9,13,12,3,2] [] Required := by
  refine advance 9 11 ?_ step442023
  decide +kernel

theorem step389607 : Forces 13 101 14 [1,7,11,0,4,6,0,9,13,12,3,2] [] Required := by
  refine splitGap ?_ step425705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step425706⟩, True.intro⟩, True.intro⟩, step425707⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321934 : Forces 13 101 13 [1,7,11,0,4,6,0,9,0,12,3,2] [] Required := by
  refine splitGap ?_ step389604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step389605⟩, True.intro⟩, True.intro⟩, step389606⟩, True.intro⟩, step389607⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228406 : Forces 13 101 12 [1,7,11,0,4,6,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step321930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step321931⟩, True.intro⟩, True.intro⟩, step321932⟩, True.intro⟩, step321933⟩, step321934⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321935 : Forces 13 101 13 [1,7,0,11,4,6,0,9,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step321936 : Forces 13 101 13 [1,7,12,11,4,6,0,9,0,0,3,2] [] Required := by
  refine priced 8 [(1,p 0x1964b4a0990730839439c8)] ?_
  decide +kernel

theorem step321937 : Forces 13 101 13 [1,7,0,11,4,6,12,9,0,0,3,2] [] Required := by
  refine collision 3 6 6 8 21 ?_
  decide +kernel

theorem step321938 : Forces 13 101 13 [1,7,0,11,4,6,0,9,12,0,3,2] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step321939 : Forces 13 101 13 [1,7,0,11,4,6,0,9,0,12,3,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step228407 : Forces 13 101 12 [1,7,0,11,4,6,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step321935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321936⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321937⟩, True.intro⟩, step321938⟩, step321939⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321940 : Forces 13 101 13 [1,7,0,0,4,6,11,9,0,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step321941 : Forces 13 101 13 [1,7,12,0,4,6,11,9,0,0,3,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step389608 : Forces 13 101 14 [1,7,0,12,4,6,11,9,0,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step389609 : Forces 13 101 14 [1,7,13,12,4,6,11,9,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step389610 : Forces 13 101 14 [1,7,0,12,4,6,11,9,13,0,3,2] [] Required := by
  refine collision 3 6 7 9 22 ?_
  decide +kernel

theorem step389611 : Forces 13 101 14 [1,7,0,12,4,6,11,9,0,13,3,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step321942 : Forces 13 101 13 [1,7,0,12,4,6,11,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step389608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389609⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389610⟩, step389611⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321943 : Forces 13 101 13 [1,7,0,0,4,6,11,9,12,0,3,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step321944 : Forces 13 101 13 [1,7,0,0,4,6,11,9,0,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step228408 : Forces 13 101 12 [1,7,0,0,4,6,11,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step321940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321941⟩, step321942⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321943⟩, step321944⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321945 : Forces 13 101 13 [1,7,0,0,4,6,0,9,11,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step321946 : Forces 13 101 13 [1,7,12,0,4,6,0,9,11,0,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step389612 : Forces 13 101 14 [1,7,0,12,4,6,0,9,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step389613 : Forces 13 101 14 [1,7,13,12,4,6,0,9,11,0,3,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step389614 : Forces 13 101 14 [1,7,0,12,4,6,13,9,11,0,3,2] [] Required := by
  refine collision 3 6 6 8 22 ?_
  decide +kernel

theorem step389615 : Forces 13 101 14 [1,7,0,12,4,6,0,9,11,13,3,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step321947 : Forces 13 101 13 [1,7,0,12,4,6,0,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step389612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389613⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389614⟩, True.intro⟩, True.intro⟩, step389615⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389616 : Forces 13 101 14 [1,7,0,0,4,6,12,9,11,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step389617 : Forces 13 101 14 [1,7,13,0,4,6,12,9,11,0,3,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step425708 : Forces 13 101 15 [1,7,0,13,4,6,12,9,11,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step425709 : Forces 13 101 15 [1,7,14,13,4,6,12,9,11,0,3,2] [] Required := by
  refine collision 1 3 6 8 21 ?_
  decide +kernel

theorem step425710 : Forces 13 101 15 [1,7,0,13,4,6,12,9,11,14,3,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step389618 : Forces 13 101 14 [1,7,0,13,4,6,12,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step425708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425709⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425710⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389619 : Forces 13 101 14 [1,7,0,0,4,6,12,9,11,13,3,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step321948 : Forces 13 101 13 [1,7,0,0,4,6,12,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step389616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389617⟩, step389618⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389619⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389620 : Forces 13 101 14 [1,7,0,0,4,6,0,9,11,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step389621 : Forces 13 101 14 [1,7,13,0,4,6,0,9,11,12,3,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step389622 : Forces 13 101 14 [1,7,0,13,4,6,0,9,11,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step389623 : Forces 13 101 14 [1,7,0,0,4,6,13,9,11,12,3,2] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step321949 : Forces 13 101 13 [1,7,0,0,4,6,0,9,11,12,3,2] [] Required := by
  refine splitGap ?_ step389620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389621⟩, step389622⟩, True.intro⟩, True.intro⟩, step389623⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228409 : Forces 13 101 12 [1,7,0,0,4,6,0,9,11,0,3,2] [] Required := by
  refine splitGap ?_ step321945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321946⟩, step321947⟩, True.intro⟩, True.intro⟩, step321948⟩, True.intro⟩, True.intro⟩, step321949⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321950 : Forces 13 101 13 [1,7,0,0,4,6,0,9,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step389624 : Forces 13 101 14 [1,7,12,0,4,6,0,9,0,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step389625 : Forces 13 101 14 [1,7,12,13,4,6,0,9,0,11,3,2] [] Required := by
  refine priced 2 [(2,p 0x94a439ce)] ?_
  decide +kernel

theorem step389626 : Forces 13 101 14 [1,7,12,0,4,6,13,9,0,11,3,2] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step442024 : Forces 13 101 16 [1,7,12,0,4,6,0,9,13,11,3,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step442025 : Forces 13 101 16 [1,7,12,15,4,6,0,9,13,11,3,2] [] Required := by
  refine collision 2 4 8 11 27 ?_
  decide +kernel

theorem step442026 : Forces 13 101 16 [1,7,12,0,4,6,15,9,13,11,3,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step425711 : Forces 13 101 15 [1,7,12,0,4,6,0,9,13,11,3,2] [] Required := by
  refine splitGap ?_ step442024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step442025⟩, True.intro⟩, True.intro⟩, step442026⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389627 : Forces 13 101 14 [1,7,12,0,4,6,0,9,13,11,3,2] [] Required := by
  refine advance 9 11 ?_ step425711
  decide +kernel

theorem step321951 : Forces 13 101 13 [1,7,12,0,4,6,0,9,0,11,3,2] [] Required := by
  refine splitGap ?_ step389624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step389625⟩, True.intro⟩, True.intro⟩, step389626⟩, True.intro⟩, step389627⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321952 : Forces 13 101 13 [1,7,0,12,4,6,0,9,0,11,3,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step389628 : Forces 13 101 14 [1,7,0,0,4,6,12,9,0,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step389629 : Forces 13 101 14 [1,7,13,0,4,6,12,9,0,11,3,2] [] Required := by
  refine collision 0 3 6 8 21 ?_
  decide +kernel

theorem step389630 : Forces 13 101 14 [1,7,0,13,4,6,12,9,0,11,3,2] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step389631 : Forces 13 101 14 [1,7,0,0,4,6,12,9,13,11,3,2] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step321953 : Forces 13 101 13 [1,7,0,0,4,6,12,9,0,11,3,2] [] Required := by
  refine splitGap ?_ step389628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389629⟩, step389630⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389631⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389632 : Forces 13 101 14 [1,7,0,0,4,6,0,9,12,11,3,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step389633 : Forces 13 101 14 [1,7,13,0,4,6,0,9,12,11,3,2] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step389634 : Forces 13 101 14 [1,7,0,13,4,6,0,9,12,11,3,2] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step389635 : Forces 13 101 14 [1,7,0,0,4,6,13,9,12,11,3,2] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step321954 : Forces 13 101 13 [1,7,0,0,4,6,0,9,12,11,3,2] [] Required := by
  refine splitGap ?_ step389632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389633⟩, step389634⟩, True.intro⟩, True.intro⟩, step389635⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228410 : Forces 13 101 12 [1,7,0,0,4,6,0,9,0,11,3,2] [] Required := by
  refine splitGap ?_ step321950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321951⟩, step321952⟩, True.intro⟩, True.intro⟩, step321953⟩, True.intro⟩, step321954⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step149752 : Forces 13 101 11 [1,7,0,0,4,6,0,9,0,0,3,2] [] Required := by
  refine splitGap ?_ step228405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step228406⟩, step228407⟩, True.intro⟩, True.intro⟩, step228408⟩, True.intro⟩, step228409⟩, step228410⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87662 : Forces 13 101 10 [1,7,0,0,4,6,0,9,0,0,3,2] [] Required := by
  refine advance 4 6 ?_ step149752
  decide +kernel

theorem step228411 : Forces 13 101 12 [1,7,0,0,4,6,0,0,9,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step321955 : Forces 13 101 13 [1,7,11,0,4,6,0,0,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step321956 : Forces 13 101 13 [1,7,11,12,4,6,0,0,9,0,3,2] [] Required := by
  refine priced 10000 [(667,p 0x19314932992730839439c8),(666,p 0xc98a4934c839839ca)] ?_
  decide +kernel

theorem step321957 : Forces 13 101 13 [1,7,11,0,4,6,12,0,9,0,3,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step389636 : Forces 13 101 14 [1,7,11,0,4,6,0,12,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step389637 : Forces 13 101 14 [1,7,11,13,4,6,0,12,9,0,3,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step389638 : Forces 13 101 14 [1,7,11,0,4,6,13,12,9,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step389639 : Forces 13 101 14 [1,7,11,0,4,6,0,12,9,13,3,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step321958 : Forces 13 101 13 [1,7,11,0,4,6,0,12,9,0,3,2] [] Required := by
  refine splitGap ?_ step389636 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step389637⟩, True.intro⟩, True.intro⟩, step389638⟩, True.intro⟩, True.intro⟩, step389639⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389640 : Forces 13 101 14 [1,7,11,0,4,6,0,0,9,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x32992730839478a41852082902),(1,p 0x26990730739468841842082102),(1,p 0x134473982908)] ?_
  decide +kernel

theorem step389641 : Forces 13 101 14 [1,7,11,13,4,6,0,0,9,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step389642 : Forces 13 101 14 [1,7,11,0,4,6,13,0,9,12,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step425712 : Forces 13 101 15 [1,7,11,0,4,6,0,13,9,12,3,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839478a41852082902),(1,p 0x990730739468841842082102),(1,p 0x4473982908)] ?_
  decide +kernel

theorem step425713 : Forces 13 101 15 [1,7,11,14,4,6,0,13,9,12,3,2] [] Required := by
  refine collision 3 6 8 11 24 ?_
  decide +kernel

theorem step425714 : Forces 13 101 15 [1,7,11,0,4,6,14,13,9,12,3,2] [] Required := by
  refine collision 4 7 8 11 24 ?_
  decide +kernel

theorem step389643 : Forces 13 101 14 [1,7,11,0,4,6,0,13,9,12,3,2] [] Required := by
  refine splitGap ?_ step425712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step425713⟩, True.intro⟩, True.intro⟩, step425714⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321959 : Forces 13 101 13 [1,7,11,0,4,6,0,0,9,12,3,2] [] Required := by
  refine splitGap ?_ step389640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step389641⟩, True.intro⟩, True.intro⟩, step389642⟩, step389643⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228412 : Forces 13 101 12 [1,7,11,0,4,6,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step321955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step321956⟩, True.intro⟩, True.intro⟩, step321957⟩, step321958⟩, True.intro⟩, step321959⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321960 : Forces 13 101 13 [1,7,0,11,4,6,0,0,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step321961 : Forces 13 101 13 [1,7,12,11,4,6,0,0,9,0,3,2] [] Required := by
  refine priced 10000 [(667,p 0x19314932992730839439c8),(666,p 0xc98a4934c839839ca)] ?_
  decide +kernel

theorem step389644 : Forces 13 101 14 [1,7,0,11,4,6,12,0,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step389645 : Forces 13 101 14 [1,7,13,11,4,6,12,0,9,0,3,2] [] Required := by
  refine collision 0 3 3 6 21 ?_
  decide +kernel

theorem step389646 : Forces 13 101 14 [1,7,0,11,4,6,12,13,9,0,3,2] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step389647 : Forces 13 101 14 [1,7,0,11,4,6,12,0,9,13,3,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step321962 : Forces 13 101 13 [1,7,0,11,4,6,12,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step389644 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389645⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389646⟩, True.intro⟩, step389647⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321963 : Forces 13 101 13 [1,7,0,11,4,6,0,12,9,0,3,2] [] Required := by
  refine collision 3 6 7 9 21 ?_
  decide +kernel

theorem step321964 : Forces 13 101 13 [1,7,0,11,4,6,0,0,9,12,3,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step228413 : Forces 13 101 12 [1,7,0,11,4,6,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step321960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321961⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321962⟩, step321963⟩, True.intro⟩, step321964⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321965 : Forces 13 101 13 [1,7,0,0,4,6,11,0,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step389648 : Forces 13 101 14 [1,7,12,0,4,6,11,0,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step389649 : Forces 13 101 14 [1,7,12,13,4,6,11,0,9,0,3,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step425715 : Forces 13 101 15 [1,7,12,0,4,6,11,13,9,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step425716 : Forces 13 101 15 [1,7,12,14,4,6,11,13,9,0,3,2] [] Required := by
  refine collision 1 4 6 9 33 ?_
  decide +kernel

theorem step425717 : Forces 13 101 15 [1,7,12,0,4,6,11,13,9,14,3,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step389650 : Forces 13 101 14 [1,7,12,0,4,6,11,13,9,0,3,2] [] Required := by
  refine splitGap ?_ step425715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step425716⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425717⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step425718 : Forces 13 101 15 [1,7,12,0,4,6,11,0,9,13,3,2] [14] Required := by
  refine priced 18 [(1,p 0x19250712830841478a41852082902),(1,p 0x992838841868841842082102),(1,p 0x4c841c2908)] ?_
  decide +kernel

theorem step425719 : Forces 13 101 15 [1,7,12,14,4,6,11,0,9,13,3,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step425720 : Forces 13 101 15 [1,7,12,0,4,6,11,14,9,13,3,2] [] Required := by
  refine collision 6 8 8 11 25 ?_
  decide +kernel

theorem step389651 : Forces 13 101 14 [1,7,12,0,4,6,11,0,9,13,3,2] [] Required := by
  refine splitGap ?_ step425718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step425719⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425720⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321966 : Forces 13 101 13 [1,7,12,0,4,6,11,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step389648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step389649⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389650⟩, True.intro⟩, step389651⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389652 : Forces 13 101 14 [1,7,0,12,4,6,11,0,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step389653 : Forces 13 101 14 [1,7,13,12,4,6,11,0,9,0,3,2] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step389654 : Forces 13 101 14 [1,7,0,12,4,6,11,13,9,0,3,2] [] Required := by
  refine collision 3 6 7 9 22 ?_
  decide +kernel

theorem step389655 : Forces 13 101 14 [1,7,0,12,4,6,11,0,9,13,3,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step321967 : Forces 13 101 13 [1,7,0,12,4,6,11,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step389652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389653⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389654⟩, True.intro⟩, step389655⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321968 : Forces 13 101 13 [1,7,0,0,4,6,11,12,9,0,3,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step321969 : Forces 13 101 13 [1,7,0,0,4,6,11,0,9,12,3,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step228414 : Forces 13 101 12 [1,7,0,0,4,6,11,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step321965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321966⟩, step321967⟩, True.intro⟩, True.intro⟩, True.intro⟩, step321968⟩, True.intro⟩, step321969⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step321970 : Forces 13 101 13 [1,7,0,0,4,6,0,11,9,0,3,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step321971 : Forces 13 101 13 [1,7,12,0,4,6,0,11,9,0,3,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step389656 : Forces 13 101 14 [1,7,0,12,4,6,0,11,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step389657 : Forces 13 101 14 [1,7,13,12,4,6,0,11,9,0,3,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step425721 : Forces 13 101 15 [1,7,0,12,4,6,13,11,9,0,3,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step425722 : Forces 13 101 15 [1,7,14,12,4,6,13,11,9,0,3,2] [] Required := by
  refine collision 1 4 6 9 33 ?_
  decide +kernel

theorem step425723 : Forces 13 101 15 [1,7,0,12,4,6,13,11,9,14,3,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step389658 : Forces 13 101 14 [1,7,0,12,4,6,13,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step425721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step425722⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step425723⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389659 : Forces 13 101 14 [1,7,0,12,4,6,0,11,9,13,3,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step321972 : Forces 13 101 13 [1,7,0,12,4,6,0,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step389656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389657⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389658⟩, True.intro⟩, True.intro⟩, step389659⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389660 : Forces 13 101 14 [1,7,0,0,4,6,12,11,9,0,3,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step389661 : Forces 13 101 14 [1,7,13,0,4,6,12,11,9,0,3,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step389662 : Forces 13 101 14 [1,7,0,13,4,6,12,11,9,0,3,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step389663 : Forces 13 101 14 [1,7,0,0,4,6,12,11,9,13,3,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step321973 : Forces 13 101 13 [1,7,0,0,4,6,12,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step389660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389661⟩, step389662⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step389663⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step389664 : Forces 13 101 14 [1,7,0,0,4,6,0,11,9,12,3,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step389665 : Forces 13 101 14 [1,7,13,0,4,6,0,11,9,12,3,2] [] Required := by
  refine collision 0 3 8 10 21 ?_
  decide +kernel

theorem step389666 : Forces 13 101 14 [1,7,0,13,4,6,0,11,9,12,3,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step389667 : Forces 13 101 14 [1,7,0,0,4,6,13,11,9,12,3,2] [] Required := by
  refine collision 6 8 8 11 24 ?_
  decide +kernel

theorem step321974 : Forces 13 101 13 [1,7,0,0,4,6,0,11,9,12,3,2] [] Required := by
  refine splitGap ?_ step389664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step389665⟩, step389666⟩, True.intro⟩, True.intro⟩, step389667⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228415 : Forces 13 101 12 [1,7,0,0,4,6,0,11,9,0,3,2] [] Required := by
  refine splitGap ?_ step321970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step321971⟩, step321972⟩, True.intro⟩, True.intro⟩, step321973⟩, True.intro⟩, True.intro⟩, step321974⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step228416 : Forces 13 101 12 [1,7,0,0,4,6,0,0,9,11,3,2] [] Required := by
  refine priced 10000 [(1429,p 0x4d11ce60e728d24318818c2),(1428,p 0x4cf1ce60e728d1c318818c2)] ?_
  decide +kernel

theorem step149753 : Forces 13 101 11 [1,7,0,0,4,6,0,0,9,0,3,2] [] Required := by
  refine splitGap ?_ step228411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step228412⟩, step228413⟩, True.intro⟩, True.intro⟩, step228414⟩, step228415⟩, True.intro⟩, step228416⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step87663 : Forces 13 101 10 [1,7,0,0,4,6,0,0,9,0,3,2] [] Required := by
  refine advance 4 6 ?_ step149753
  decide +kernel

theorem step87664 : Forces 13 101 10 [1,7,0,0,4,6,0,0,0,9,3,2] [] Required := by
  refine priced 4 [(1,p 0x1344f1ce61618c6),(1,p 0x4d11ce71618c6),(1,p 0x1344739c18c6),(1,p 0x4c842018c6)] ?_
  decide +kernel

theorem step42361 : Forces 13 101 9 [1,7,0,0,4,6,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step87658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step87659⟩, step87660⟩, True.intro⟩, True.intro⟩, step87661⟩, step87662⟩, step87663⟩, step87664⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19148 : Forces 13 101 8 [1,7,0,0,4,6,0,0,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step42361
  decide +kernel

end Pure13L101
