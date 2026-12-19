import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step93879 : Forces 13 101 10 [3,1,0,0,6,0,0,8,0,0,2,5] [9] Required := by
  refine priced 18 [(1,p 0x659312826990628f2c518828c2),(1,p 0x65925282688e628d24418820c2),(1,p 0x65325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step93880 : Forces 13 101 10 [3,1,9,0,6,0,0,8,0,0,2,5] [] Required := by
  refine priced 11 [(1,p 0x32c96941344831468a41852082902),(1,p 0x3299294113c63142908),(1,p 0x25291e318c)] ?_
  decide +kernel

theorem step93881 : Forces 13 101 10 [3,1,0,9,6,0,0,8,0,0,2,5] [] Required := by
  refine priced 10000 [(556,p 0x32c9894134c831439882c518828c2),(555,p 0x32c96941344831439882c518828c2),(278,p 0x2d4a1e318c)] ?_
  decide +kernel

theorem step157683 : Forces 13 101 11 [3,1,0,0,6,9,0,8,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step157684 : Forces 13 101 11 [3,1,10,0,6,9,0,8,0,0,2,5] [] Required := by
  refine priced 10002 [(513,p 0x1964c4a0992730939478c41862083102),(1282,p 0xca64a504473982908),(769,p 0x2e992940739c2108),(257,p 0x94a439ce)] ?_
  decide +kernel

theorem step157685 : Forces 13 101 11 [3,1,0,10,6,9,0,8,0,0,2,5] [] Required := by
  refine priced 10002 [(256,p 0x1964c4a0b92730939441c834618830c2),(513,p 0x1964c4a0990730839439c82c518828c2),(257,p 0x1964b4a0990730839439c82c518828c2),(512,p 0xa52839ce)] ?_
  decide +kernel

theorem step240477 : Forces 13 101 12 [3,1,0,0,6,9,10,8,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step240478 : Forces 13 101 12 [3,1,11,0,6,9,10,8,0,0,2,5] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step335950 : Forces 13 101 13 [3,1,0,11,6,9,10,8,0,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step335951 : Forces 13 101 13 [3,1,12,11,6,9,10,8,0,0,2,5] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step335952 : Forces 13 101 13 [3,1,0,11,6,9,10,8,12,0,2,5] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e34618828c2)] ?_
  decide +kernel

theorem step335953 : Forces 13 101 13 [3,1,0,11,6,9,10,8,0,12,2,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step240479 : Forces 13 101 12 [3,1,0,11,6,9,10,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step335950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335951⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335952⟩, step335953⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240480 : Forces 13 101 12 [3,1,0,0,6,9,10,8,11,0,2,5] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step240481 : Forces 13 101 12 [3,1,0,0,6,9,10,8,0,11,2,5] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step157686 : Forces 13 101 11 [3,1,0,0,6,9,10,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step240477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240478⟩, step240479⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240480⟩, step240481⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240482 : Forces 13 101 12 [3,1,0,0,6,9,0,8,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step240483 : Forces 13 101 12 [3,1,11,0,6,9,0,8,10,0,2,5] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step240484 : Forces 13 101 12 [3,1,0,11,6,9,0,8,10,0,2,5] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step335954 : Forces 13 101 13 [3,1,0,0,6,9,11,8,10,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step429614 : Forces 13 101 15 [3,1,12,0,6,9,11,8,10,0,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step429615 : Forces 13 101 15 [3,1,12,14,6,9,11,8,10,0,2,5] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step429616 : Forces 13 101 15 [3,1,12,0,6,9,11,8,10,14,2,5] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step397251 : Forces 13 101 14 [3,1,12,0,6,9,11,8,10,0,2,5] [] Required := by
  refine splitGap ?_ step429614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step429615⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429616⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335955 : Forces 13 101 13 [3,1,12,0,6,9,11,8,10,0,2,5] [] Required := by
  refine advance 1 3 ?_ step397251
  decide +kernel

theorem step335956 : Forces 13 101 13 [3,1,0,12,6,9,11,8,10,0,2,5] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step335957 : Forces 13 101 13 [3,1,0,0,6,9,11,8,10,12,2,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step240485 : Forces 13 101 12 [3,1,0,0,6,9,11,8,10,0,2,5] [] Required := by
  refine splitGap ?_ step335954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335955⟩, step335956⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335957⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240486 : Forces 13 101 12 [3,1,0,0,6,9,0,8,10,11,2,5] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step157687 : Forces 13 101 11 [3,1,0,0,6,9,0,8,10,0,2,5] [] Required := by
  refine splitGap ?_ step240482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240483⟩, step240484⟩, True.intro⟩, True.intro⟩, step240485⟩, True.intro⟩, True.intro⟩, step240486⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240487 : Forces 13 101 12 [3,1,0,0,6,9,0,8,0,10,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step240488 : Forces 13 101 12 [3,1,11,0,6,9,0,8,0,10,2,5] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step240489 : Forces 13 101 12 [3,1,0,11,6,9,0,8,0,10,2,5] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step397252 : Forces 13 101 14 [3,1,0,0,6,9,11,8,0,10,2,5] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step397253 : Forces 13 101 14 [3,1,13,0,6,9,11,8,0,10,2,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step397254 : Forces 13 101 14 [3,1,0,13,6,9,11,8,0,10,2,5] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step397255 : Forces 13 101 14 [3,1,0,0,6,9,11,8,13,10,2,5] [] Required := by
  refine priced 9 [(3,p 0xb1c318818c2)] ?_
  decide +kernel

theorem step335958 : Forces 13 101 13 [3,1,0,0,6,9,11,8,0,10,2,5] [] Required := by
  refine splitGap ?_ step397252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step397253⟩, step397254⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397255⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240490 : Forces 13 101 12 [3,1,0,0,6,9,11,8,0,10,2,5] [] Required := by
  refine advance 9 11 ?_ step335958
  decide +kernel

theorem step240491 : Forces 13 101 12 [3,1,0,0,6,9,0,8,11,10,2,5] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step157688 : Forces 13 101 11 [3,1,0,0,6,9,0,8,0,10,2,5] [] Required := by
  refine splitGap ?_ step240487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240488⟩, step240489⟩, True.intro⟩, True.intro⟩, step240490⟩, True.intro⟩, step240491⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93882 : Forces 13 101 10 [3,1,0,0,6,9,0,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step157683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157684⟩, step157685⟩, True.intro⟩, True.intro⟩, step157686⟩, True.intro⟩, step157687⟩, step157688⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157689 : Forces 13 101 11 [3,1,0,0,6,0,9,8,0,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step157690 : Forces 13 101 11 [3,1,10,0,6,0,9,8,0,0,2,5] [] Required := by
  refine priced 10000 [(769,p 0x1964b4a04a4e44831468a41852082902),(769,p 0xca64a503c63142908),(770,p 0xba64a503c63142908),(769,p 0x4a52)] ?_
  decide +kernel

theorem step240492 : Forces 13 101 12 [3,1,0,10,6,0,9,8,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step240493 : Forces 13 101 12 [3,1,11,10,6,0,9,8,0,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step240494 : Forces 13 101 12 [3,1,0,10,6,11,9,8,0,0,2,5] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step240495 : Forces 13 101 12 [3,1,0,10,6,0,9,8,11,0,2,5] [] Required := by
  refine priced 9999 [(317,p 0xc98a48c5205a8e4c831441882c518828c2),(159,p 0xc98a48b520528e4c831439882c518828c2),(476,p 0x64c5245a904c831439882c518828c2),(159,p 0x64c5245a9044731439882c518828c2)] ?_
  decide +kernel

theorem step240496 : Forces 13 101 12 [3,1,0,10,6,0,9,8,0,11,2,5] [] Required := by
  refine priced 9 [(1,p 0x64c4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step157691 : Forces 13 101 11 [3,1,0,10,6,0,9,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step240492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240493⟩, True.intro⟩, True.intro⟩, step240494⟩, True.intro⟩, True.intro⟩, step240495⟩, step240496⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240497 : Forces 13 101 12 [3,1,0,0,6,10,9,8,0,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step240498 : Forces 13 101 12 [3,1,11,0,6,10,9,8,0,0,2,5] [] Required := by
  refine priced 2 [(1,p 0x174c94a02908)] ?_
  decide +kernel

theorem step240499 : Forces 13 101 12 [3,1,0,11,6,10,9,8,0,0,2,5] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step240500 : Forces 13 101 12 [3,1,0,0,6,10,9,8,11,0,2,5] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step335959 : Forces 13 101 13 [3,1,0,0,6,10,9,8,0,11,2,5] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step335960 : Forces 13 101 13 [3,1,12,0,6,10,9,8,0,11,2,5] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step335961 : Forces 13 101 13 [3,1,0,12,6,10,9,8,0,11,2,5] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step335962 : Forces 13 101 13 [3,1,0,0,6,10,9,8,12,11,2,5] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step240501 : Forces 13 101 12 [3,1,0,0,6,10,9,8,0,11,2,5] [] Required := by
  refine splitGap ?_ step335959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335960⟩, step335961⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335962⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157692 : Forces 13 101 11 [3,1,0,0,6,10,9,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step240497 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240498⟩, step240499⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240500⟩, step240501⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240502 : Forces 13 101 12 [3,1,0,0,6,0,9,8,10,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step397256 : Forces 13 101 14 [3,1,11,0,6,0,9,8,10,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step397257 : Forces 13 101 14 [3,1,11,13,6,0,9,8,10,0,2,5] [] Required := by
  refine priced 8 [(1,p 0x64c5245a904c83143188)] ?_
  decide +kernel

theorem step429617 : Forces 13 101 15 [3,1,11,0,6,13,9,8,10,0,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step429618 : Forces 13 101 15 [3,1,11,14,6,13,9,8,10,0,2,5] [] Required := by
  refine priced 7 [(1,p 0x64c5245290)] ?_
  decide +kernel

theorem step429619 : Forces 13 101 15 [3,1,11,0,6,13,9,8,10,14,2,5] [] Required := by
  refine priced 11 [(1,p 0x78a41852082902),(1,p 0x2108)] ?_
  decide +kernel

theorem step397258 : Forces 13 101 14 [3,1,11,0,6,13,9,8,10,0,2,5] [] Required := by
  refine splitGap ?_ step429617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step429618⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429619⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step397259 : Forces 13 101 14 [3,1,11,0,6,0,9,8,10,13,2,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step335963 : Forces 13 101 13 [3,1,11,0,6,0,9,8,10,0,2,5] [] Required := by
  refine splitGap ?_ step397256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step397257⟩, True.intro⟩, step397258⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397259⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240503 : Forces 13 101 12 [3,1,11,0,6,0,9,8,10,0,2,5] [] Required := by
  refine advance 1 3 ?_ step335963
  decide +kernel

theorem step240504 : Forces 13 101 12 [3,1,0,11,6,0,9,8,10,0,2,5] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step240505 : Forces 13 101 12 [3,1,0,0,6,11,9,8,10,0,2,5] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step240506 : Forces 13 101 12 [3,1,0,0,6,0,9,8,10,11,2,5] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step157693 : Forces 13 101 11 [3,1,0,0,6,0,9,8,10,0,2,5] [] Required := by
  refine splitGap ?_ step240502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240503⟩, step240504⟩, True.intro⟩, step240505⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240506⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157694 : Forces 13 101 11 [3,1,0,0,6,0,9,8,0,10,2,5] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step93883 : Forces 13 101 10 [3,1,0,0,6,0,9,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step157689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157690⟩, step157691⟩, True.intro⟩, step157692⟩, True.intro⟩, True.intro⟩, step157693⟩, step157694⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157695 : Forces 13 101 11 [3,1,0,0,6,0,0,8,9,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step157696 : Forces 13 101 11 [3,1,10,0,6,0,0,8,9,0,2,5] [] Required := by
  refine priced 9 [(1,p 0x19314918a41344831468a41852082902),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step157697 : Forces 13 101 11 [3,1,0,10,6,0,0,8,9,0,2,5] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step240507 : Forces 13 101 12 [3,1,0,0,6,10,0,8,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step240508 : Forces 13 101 12 [3,1,11,0,6,10,0,8,9,0,2,5] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839468a41852082902),(1,p 0x39ce)] ?_
  decide +kernel

theorem step240509 : Forces 13 101 12 [3,1,0,11,6,10,0,8,9,0,2,5] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step335964 : Forces 13 101 13 [3,1,0,0,6,10,11,8,9,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step335965 : Forces 13 101 13 [3,1,12,0,6,10,11,8,9,0,2,5] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step335966 : Forces 13 101 13 [3,1,0,12,6,10,11,8,9,0,2,5] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step335967 : Forces 13 101 13 [3,1,0,0,6,10,11,8,9,12,2,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step240510 : Forces 13 101 12 [3,1,0,0,6,10,11,8,9,0,2,5] [] Required := by
  refine splitGap ?_ step335964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335965⟩, step335966⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335967⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240511 : Forces 13 101 12 [3,1,0,0,6,10,0,8,9,11,2,5] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step157698 : Forces 13 101 11 [3,1,0,0,6,10,0,8,9,0,2,5] [] Required := by
  refine splitGap ?_ step240507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240508⟩, step240509⟩, True.intro⟩, True.intro⟩, step240510⟩, True.intro⟩, True.intro⟩, step240511⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240512 : Forces 13 101 12 [3,1,0,0,6,0,10,8,9,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step240513 : Forces 13 101 12 [3,1,11,0,6,0,10,8,9,0,2,5] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c831468a41852082902),(1,p 0x318c)] ?_
  decide +kernel

theorem step240514 : Forces 13 101 12 [3,1,0,11,6,0,10,8,9,0,2,5] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step240515 : Forces 13 101 12 [3,1,0,0,6,11,10,8,9,0,2,5] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step240516 : Forces 13 101 12 [3,1,0,0,6,0,10,8,9,11,2,5] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step157699 : Forces 13 101 11 [3,1,0,0,6,0,10,8,9,0,2,5] [] Required := by
  refine splitGap ?_ step240512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240513⟩, step240514⟩, True.intro⟩, step240515⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240516⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157700 : Forces 13 101 11 [3,1,0,0,6,0,0,8,9,10,2,5] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step93884 : Forces 13 101 10 [3,1,0,0,6,0,0,8,9,0,2,5] [] Required := by
  refine splitGap ?_ step157695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157696⟩, step157697⟩, True.intro⟩, step157698⟩, step157699⟩, True.intro⟩, True.intro⟩, step157700⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93885 : Forces 13 101 10 [3,1,0,0,6,0,0,8,0,9,2,5] [] Required := by
  refine priced 10003 [(667,p 0x19312826890628f2c518828c2),(1333,p 0x1525282278c628b1c318818c2),(667,p 0x3c63182108)] ?_
  decide +kernel

theorem step45778 : Forces 13 101 9 [3,1,0,0,6,0,0,8,0,0,2,5] [] Required := by
  refine splitGap ?_ step93879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93880⟩, step93881⟩, True.intro⟩, step93882⟩, step93883⟩, True.intro⟩, step93884⟩, step93885⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93886 : Forces 13 101 10 [3,1,0,0,6,0,0,0,8,0,2,5] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f2c518828c2),(1,p 0x64c5249a688e628d24418820c2),(1,p 0xc5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step93887 : Forces 13 101 10 [3,1,9,0,6,0,0,0,8,0,2,5] [] Required := by
  refine priced 10 [(1,p 0x3262925d33c731468a41852082902),(1,p 0x5a9444f3463142108),(3,p 0x89e318c)] ?_
  decide +kernel

theorem step93888 : Forces 13 101 10 [3,1,0,9,6,0,0,0,8,0,2,5] [] Required := by
  refine priced 10000 [(741,p 0x3262926534c831439882c518828c2),(370,p 0x3262925d344731439882c518828c2),(185,p 0x2d4a1e318c)] ?_
  decide +kernel

theorem step157701 : Forces 13 101 11 [3,1,0,0,6,9,0,0,8,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step157702 : Forces 13 101 11 [3,1,10,0,6,9,0,0,8,0,2,5] [] Required := by
  refine priced 9998 [(769,p 0x19314932992730839478c41862082902),(769,p 0x5a9444739c2108),(1539,p 0x294a2239ce)] ?_
  decide +kernel

theorem step157703 : Forces 13 101 11 [3,1,0,10,6,9,0,0,8,0,2,5] [] Required := by
  refine priced 84 [(6,p 0x19314932992730839439c82c518828c2),(3,p 0x1931492e990730739439c82c518828c2),(1,p 0xc98a49344739839ca1c318818c2)] ?_
  decide +kernel

theorem step240517 : Forces 13 101 12 [3,1,0,0,6,9,10,0,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step240518 : Forces 13 101 12 [3,1,11,0,6,9,10,0,8,0,2,5] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step335968 : Forces 13 101 13 [3,1,0,11,6,9,10,0,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step335969 : Forces 13 101 13 [3,1,12,11,6,9,10,0,8,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step335970 : Forces 13 101 13 [3,1,0,11,6,9,10,12,8,0,2,5] [] Required := by
  refine priced 9 [(1,p 0x64c52462902c518828c2)] ?_
  decide +kernel

theorem step335971 : Forces 13 101 13 [3,1,0,11,6,9,10,0,8,12,2,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step240519 : Forces 13 101 12 [3,1,0,11,6,9,10,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step335968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335969⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335970⟩, True.intro⟩, step335971⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240520 : Forces 13 101 12 [3,1,0,0,6,9,10,11,8,0,2,5] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step240521 : Forces 13 101 12 [3,1,0,0,6,9,10,0,8,11,2,5] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step157704 : Forces 13 101 11 [3,1,0,0,6,9,10,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step240517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240518⟩, step240519⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240520⟩, True.intro⟩, step240521⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240522 : Forces 13 101 12 [3,1,0,0,6,9,0,10,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step240523 : Forces 13 101 12 [3,1,11,0,6,9,0,10,8,0,2,5] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step240524 : Forces 13 101 12 [3,1,0,11,6,9,0,10,8,0,2,5] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step335972 : Forces 13 101 13 [3,1,0,0,6,9,11,10,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step429620 : Forces 13 101 15 [3,1,12,0,6,9,11,10,8,0,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step429621 : Forces 13 101 15 [3,1,12,14,6,9,11,10,8,0,2,5] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step429622 : Forces 13 101 15 [3,1,12,0,6,9,11,10,8,14,2,5] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step397260 : Forces 13 101 14 [3,1,12,0,6,9,11,10,8,0,2,5] [] Required := by
  refine splitGap ?_ step429620 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step429621⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429622⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335973 : Forces 13 101 13 [3,1,12,0,6,9,11,10,8,0,2,5] [] Required := by
  refine advance 1 3 ?_ step397260
  decide +kernel

theorem step335974 : Forces 13 101 13 [3,1,0,12,6,9,11,10,8,0,2,5] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step335975 : Forces 13 101 13 [3,1,0,0,6,9,11,10,8,12,2,5] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step240525 : Forces 13 101 12 [3,1,0,0,6,9,11,10,8,0,2,5] [] Required := by
  refine splitGap ?_ step335972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335973⟩, step335974⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335975⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240526 : Forces 13 101 12 [3,1,0,0,6,9,0,10,8,11,2,5] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step157705 : Forces 13 101 11 [3,1,0,0,6,9,0,10,8,0,2,5] [] Required := by
  refine splitGap ?_ step240522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240523⟩, step240524⟩, True.intro⟩, True.intro⟩, step240525⟩, True.intro⟩, True.intro⟩, step240526⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157706 : Forces 13 101 11 [3,1,0,0,6,9,0,0,8,10,2,5] [] Required := by
  refine priced 3 [(1,p 0x2688e730b1c318818c2)] ?_
  decide +kernel

theorem step93889 : Forces 13 101 10 [3,1,0,0,6,9,0,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step157701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157702⟩, step157703⟩, True.intro⟩, True.intro⟩, step157704⟩, step157705⟩, True.intro⟩, step157706⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157707 : Forces 13 101 11 [3,1,0,0,6,0,9,0,8,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step157708 : Forces 13 101 11 [3,1,10,0,6,0,9,0,8,0,2,5] [] Required := by
  refine priced 10 [(1,p 0x1931492e4a0e44731468a41852082902),(1,p 0xb52842103463142108),(2,p 0x8420318c)] ?_
  decide +kernel

theorem step240527 : Forces 13 101 12 [3,1,0,10,6,0,9,0,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step240528 : Forces 13 101 12 [3,1,11,10,6,0,9,0,8,0,2,5] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step335976 : Forces 13 101 13 [3,1,0,10,6,11,9,0,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step335977 : Forces 13 101 13 [3,1,12,10,6,11,9,0,8,0,2,5] [] Required := by
  refine collision 0 4 4 7 26 ?_
  decide +kernel

theorem step335978 : Forces 13 101 13 [3,1,0,10,6,11,9,12,8,0,2,5] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step335979 : Forces 13 101 13 [3,1,0,10,6,11,9,0,8,12,2,5] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step240529 : Forces 13 101 12 [3,1,0,10,6,11,9,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step335976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335977⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335978⟩, True.intro⟩, step335979⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240530 : Forces 13 101 12 [3,1,0,10,6,0,9,11,8,0,2,5] [] Required := by
  refine priced 9999 [(317,p 0xc98a48c5205a8e4c831441882c518828c2),(159,p 0xc98a48b520528e4c831439882c518828c2),(476,p 0x64c5245a904c831439882c518828c2),(159,p 0x64c5245a9044731439882c518828c2)] ?_
  decide +kernel

theorem step240531 : Forces 13 101 12 [3,1,0,10,6,0,9,0,8,11,2,5] [] Required := by
  refine priced 33 [(1,p 0x325a0e4c831439882c518828c2),(3,p 0x2e4a0e44731439882c518820c2)] ?_
  decide +kernel

theorem step157709 : Forces 13 101 11 [3,1,0,10,6,0,9,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step240527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240528⟩, True.intro⟩, True.intro⟩, step240529⟩, True.intro⟩, step240530⟩, True.intro⟩, step240531⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240532 : Forces 13 101 12 [3,1,0,0,6,10,9,0,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step397261 : Forces 13 101 14 [3,1,11,0,6,10,9,0,8,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step397262 : Forces 13 101 14 [3,1,11,13,6,10,9,0,8,0,2,5] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step429623 : Forces 13 101 15 [3,1,11,0,6,10,9,13,8,0,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step429624 : Forces 13 101 15 [3,1,11,14,6,10,9,13,8,0,2,5] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step429625 : Forces 13 101 15 [3,1,11,0,6,10,9,13,8,14,2,5] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step397263 : Forces 13 101 14 [3,1,11,0,6,10,9,13,8,0,2,5] [] Required := by
  refine splitGap ?_ step429623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step429624⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429625⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step397264 : Forces 13 101 14 [3,1,11,0,6,10,9,0,8,13,2,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step335980 : Forces 13 101 13 [3,1,11,0,6,10,9,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step397261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step397262⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397263⟩, True.intro⟩, step397264⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240533 : Forces 13 101 12 [3,1,11,0,6,10,9,0,8,0,2,5] [] Required := by
  refine advance 1 3 ?_ step335980
  decide +kernel

theorem step335981 : Forces 13 101 13 [3,1,0,11,6,10,9,0,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step335982 : Forces 13 101 13 [3,1,12,11,6,10,9,0,8,0,2,5] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step335983 : Forces 13 101 13 [3,1,0,11,6,10,9,12,8,0,2,5] [] Required := by
  refine priced 9 [(1,p 0x64c52462902c518828c2)] ?_
  decide +kernel

theorem step335984 : Forces 13 101 13 [3,1,0,11,6,10,9,0,8,12,2,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step240534 : Forces 13 101 12 [3,1,0,11,6,10,9,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step335981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335982⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335983⟩, True.intro⟩, step335984⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240535 : Forces 13 101 12 [3,1,0,0,6,10,9,11,8,0,2,5] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step240536 : Forces 13 101 12 [3,1,0,0,6,10,9,0,8,11,2,5] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step157710 : Forces 13 101 11 [3,1,0,0,6,10,9,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step240532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240533⟩, step240534⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240535⟩, True.intro⟩, step240536⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240537 : Forces 13 101 12 [3,1,0,0,6,0,9,10,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step397265 : Forces 13 101 14 [3,1,11,0,6,0,9,10,8,0,2,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step397266 : Forces 13 101 14 [3,1,11,13,6,0,9,10,8,0,2,5] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step397267 : Forces 13 101 14 [3,1,11,0,6,13,9,10,8,0,2,5] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step397268 : Forces 13 101 14 [3,1,11,0,6,0,9,10,8,13,2,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step335985 : Forces 13 101 13 [3,1,11,0,6,0,9,10,8,0,2,5] [] Required := by
  refine splitGap ?_ step397265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step397266⟩, True.intro⟩, step397267⟩, True.intro⟩, True.intro⟩, True.intro⟩, step397268⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240538 : Forces 13 101 12 [3,1,11,0,6,0,9,10,8,0,2,5] [] Required := by
  refine advance 1 3 ?_ step335985
  decide +kernel

theorem step240539 : Forces 13 101 12 [3,1,0,11,6,0,9,10,8,0,2,5] [] Required := by
  refine priced 9999 [(317,p 0xc98a48c5205a8e4c831441882c518828c2),(159,p 0xc98a48b520528e4c831439882c518828c2),(476,p 0x64c5245a904c831439882c518828c2),(159,p 0x64c5245a9044731439882c518828c2)] ?_
  decide +kernel

theorem step335986 : Forces 13 101 13 [3,1,0,0,6,11,9,10,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step429626 : Forces 13 101 15 [3,1,12,0,6,11,9,10,8,0,2,5] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step429627 : Forces 13 101 15 [3,1,12,14,6,11,9,10,8,0,2,5] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step429628 : Forces 13 101 15 [3,1,12,0,6,11,9,10,8,14,2,5] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step397269 : Forces 13 101 14 [3,1,12,0,6,11,9,10,8,0,2,5] [] Required := by
  refine splitGap ?_ step429626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step429627⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429628⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step335987 : Forces 13 101 13 [3,1,12,0,6,11,9,10,8,0,2,5] [] Required := by
  refine advance 1 3 ?_ step397269
  decide +kernel

theorem step335988 : Forces 13 101 13 [3,1,0,12,6,11,9,10,8,0,2,5] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step335989 : Forces 13 101 13 [3,1,0,0,6,11,9,10,8,12,2,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step240540 : Forces 13 101 12 [3,1,0,0,6,11,9,10,8,0,2,5] [] Required := by
  refine splitGap ?_ step335986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335987⟩, step335988⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335989⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240541 : Forces 13 101 12 [3,1,0,0,6,0,9,10,8,11,2,5] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step157711 : Forces 13 101 11 [3,1,0,0,6,0,9,10,8,0,2,5] [] Required := by
  refine splitGap ?_ step240537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240538⟩, step240539⟩, True.intro⟩, step240540⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240541⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157712 : Forces 13 101 11 [3,1,0,0,6,0,9,0,8,10,2,5] [] Required := by
  refine priced 33 [(1,p 0x64b41c990628f2c518828c2),(3,p 0x4c941c78e628b24418818c2),(3,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step93890 : Forces 13 101 10 [3,1,0,0,6,0,9,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step157707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157708⟩, step157709⟩, True.intro⟩, step157710⟩, True.intro⟩, step157711⟩, True.intro⟩, step157712⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157713 : Forces 13 101 11 [3,1,0,0,6,0,0,9,8,0,2,5] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step157714 : Forces 13 101 11 [3,1,10,0,6,0,0,9,8,0,2,5] [] Required := by
  refine priced 9 [(1,p 0x19314918a41344831468a41852082902),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step157715 : Forces 13 101 11 [3,1,0,10,6,0,0,9,8,0,2,5] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step240542 : Forces 13 101 12 [3,1,0,0,6,10,0,9,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step240543 : Forces 13 101 12 [3,1,11,0,6,10,0,9,8,0,2,5] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839468a41852082902),(1,p 0x39ce)] ?_
  decide +kernel

theorem step240544 : Forces 13 101 12 [3,1,0,11,6,10,0,9,8,0,2,5] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step335990 : Forces 13 101 13 [3,1,0,0,6,10,11,9,8,0,2,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step335991 : Forces 13 101 13 [3,1,12,0,6,10,11,9,8,0,2,5] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step335992 : Forces 13 101 13 [3,1,0,12,6,10,11,9,8,0,2,5] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step335993 : Forces 13 101 13 [3,1,0,0,6,10,11,9,8,12,2,5] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step240545 : Forces 13 101 12 [3,1,0,0,6,10,11,9,8,0,2,5] [] Required := by
  refine splitGap ?_ step335990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step335991⟩, step335992⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step335993⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240546 : Forces 13 101 12 [3,1,0,0,6,10,0,9,8,11,2,5] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step157716 : Forces 13 101 11 [3,1,0,0,6,10,0,9,8,0,2,5] [] Required := by
  refine splitGap ?_ step240542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240543⟩, step240544⟩, True.intro⟩, True.intro⟩, step240545⟩, True.intro⟩, True.intro⟩, step240546⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step240547 : Forces 13 101 12 [3,1,0,0,6,0,10,9,8,0,2,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step240548 : Forces 13 101 12 [3,1,11,0,6,0,10,9,8,0,2,5] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c831468a41852082902),(1,p 0x318c)] ?_
  decide +kernel

theorem step240549 : Forces 13 101 12 [3,1,0,11,6,0,10,9,8,0,2,5] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step240550 : Forces 13 101 12 [3,1,0,0,6,11,10,9,8,0,2,5] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step240551 : Forces 13 101 12 [3,1,0,0,6,0,10,9,8,11,2,5] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step157717 : Forces 13 101 11 [3,1,0,0,6,0,10,9,8,0,2,5] [] Required := by
  refine splitGap ?_ step240547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step240548⟩, step240549⟩, True.intro⟩, step240550⟩, True.intro⟩, True.intro⟩, True.intro⟩, step240551⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step157718 : Forces 13 101 11 [3,1,0,0,6,0,0,9,8,10,2,5] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step93891 : Forces 13 101 10 [3,1,0,0,6,0,0,9,8,0,2,5] [] Required := by
  refine splitGap ?_ step157713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step157714⟩, step157715⟩, True.intro⟩, step157716⟩, step157717⟩, True.intro⟩, True.intro⟩, step157718⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93892 : Forces 13 101 10 [3,1,0,0,6,0,0,0,8,9,2,5] [] Required := by
  refine priced 18 [(1,p 0xca6990628f2c518828c2),(1,p 0x9a688e628d24418820c2),(1,p 0x9a278c628b1c318818c2)] ?_
  decide +kernel

theorem step45779 : Forces 13 101 9 [3,1,0,0,6,0,0,0,8,0,2,5] [] Required := by
  refine splitGap ?_ step93886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93887⟩, step93888⟩, True.intro⟩, step93889⟩, step93890⟩, step93891⟩, True.intro⟩, step93892⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45780 : Forces 13 101 9 [3,1,0,0,6,0,0,0,0,8,2,5] [] Required := by
  refine priced 9999 [(526,p 0x32ba6890628f2c518828c2),(1053,p 0x2e9a278c628b1c318818c2),(1053,p 0x1345134631458e18c4),(526,p 0x4d13c63182108)] ?_
  decide +kernel

theorem step45781 : Forces 13 101 9 [3,1,0,0,0,6,0,0,0,0,2,5] [8] Required := by
  refine priced 18 [(1,p 0xcb2ca649cc44f2c518828c2),(1,p 0xcb29a641cc3cd24418820c2),(1,p 0xca69a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step45782 : Forces 13 101 9 [3,1,8,0,0,6,0,0,0,0,2,5] [] Required := by
  refine priced 10001 [(714,p 0x65955320e61e68a41852082102),(715,p 0x6574d120e61e58841842082102),(714,p 0x5d34cf1ce61a2108),(714,p 0x1344739c294a)] ?_
  decide +kernel

end Pure13L101
