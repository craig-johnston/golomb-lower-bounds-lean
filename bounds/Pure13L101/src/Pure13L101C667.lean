import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step64958 : Forces 13 101 10 [1,7,6,0,4,0,0,0,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x6596534c831478a41852082902),(1,p 0x6594d344731468841842082102),(1,p 0x6534d13c63142908)] ?_
  decide +kernel

theorem step64959 : Forces 13 101 10 [1,7,6,9,4,0,0,0,0,0,2,3] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step64960 : Forces 13 101 10 [1,7,6,0,4,9,0,0,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step119621 : Forces 13 101 11 [1,7,6,0,4,0,9,0,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step119622 : Forces 13 101 11 [1,7,6,10,4,0,9,0,0,0,2,3] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step119623 : Forces 13 101 11 [1,7,6,0,4,10,9,0,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step190478 : Forces 13 101 12 [1,7,6,0,4,0,9,10,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step190479 : Forces 13 101 12 [1,7,6,11,4,0,9,10,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step278284 : Forces 13 101 13 [1,7,6,0,4,11,9,10,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step278285 : Forces 13 101 13 [1,7,6,12,4,11,9,10,0,0,2,3] [] Required := by
  refine collision 0 5 5 8 30 ?_
  decide +kernel

theorem step445585 : Forces 13 101 17 [1,7,6,0,4,11,9,10,12,0,2,3] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step445586 : Forces 13 101 17 [1,7,6,16,4,11,9,10,12,0,2,3] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step445587 : Forces 13 101 17 [1,7,6,0,4,11,9,10,12,16,2,3] [] Required := by
  refine collision 5 8 8 11 30 ?_
  decide +kernel

theorem step435304 : Forces 13 101 16 [1,7,6,0,4,11,9,10,12,0,2,3] [] Required := by
  refine splitGap ?_ step445585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445586⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445587⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410922 : Forces 13 101 15 [1,7,6,0,4,11,9,10,12,0,2,3] [] Required := by
  refine advance 4 6 ?_ step435304
  decide +kernel

theorem step362601 : Forces 13 101 14 [1,7,6,0,4,11,9,10,12,0,2,3] [] Required := by
  refine advance 0 3 ?_ step410922
  decide +kernel

theorem step278286 : Forces 13 101 13 [1,7,6,0,4,11,9,10,12,0,2,3] [] Required := by
  refine advance 1 3 ?_ step362601
  decide +kernel

theorem step278287 : Forces 13 101 13 [1,7,6,0,4,11,9,10,0,12,2,3] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step190480 : Forces 13 101 12 [1,7,6,0,4,11,9,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step278284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step278285⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278286⟩, step278287⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278288 : Forces 13 101 13 [1,7,6,0,4,0,9,10,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step278289 : Forces 13 101 13 [1,7,6,12,4,0,9,10,11,0,2,3] [] Required := by
  refine collision 0 5 6 9 30 ?_
  decide +kernel

theorem step278290 : Forces 13 101 13 [1,7,6,0,4,12,9,10,11,0,2,3] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step278291 : Forces 13 101 13 [1,7,6,0,4,0,9,10,11,12,2,3] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step190481 : Forces 13 101 12 [1,7,6,0,4,0,9,10,11,0,2,3] [] Required := by
  refine splitGap ?_ step278288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step278289⟩, True.intro⟩, step278290⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278291⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190482 : Forces 13 101 12 [1,7,6,0,4,0,9,10,0,11,2,3] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step119624 : Forces 13 101 11 [1,7,6,0,4,0,9,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step190478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step190479⟩, True.intro⟩, step190480⟩, True.intro⟩, True.intro⟩, step190481⟩, step190482⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190483 : Forces 13 101 12 [1,7,6,0,4,0,9,0,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step190484 : Forces 13 101 12 [1,7,6,11,4,0,9,0,10,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step278292 : Forces 13 101 13 [1,7,6,0,4,11,9,0,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step278293 : Forces 13 101 13 [1,7,6,12,4,11,9,0,10,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step445588 : Forces 13 101 17 [1,7,6,0,4,11,9,12,10,0,2,3] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step445589 : Forces 13 101 17 [1,7,6,16,4,11,9,12,10,0,2,3] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step445590 : Forces 13 101 17 [1,7,6,0,4,11,9,12,10,16,2,3] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step435305 : Forces 13 101 16 [1,7,6,0,4,11,9,12,10,0,2,3] [] Required := by
  refine splitGap ?_ step445588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445589⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445590⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410923 : Forces 13 101 15 [1,7,6,0,4,11,9,12,10,0,2,3] [] Required := by
  refine advance 4 6 ?_ step435305
  decide +kernel

theorem step362602 : Forces 13 101 14 [1,7,6,0,4,11,9,12,10,0,2,3] [] Required := by
  refine advance 0 3 ?_ step410923
  decide +kernel

theorem step278294 : Forces 13 101 13 [1,7,6,0,4,11,9,12,10,0,2,3] [] Required := by
  refine advance 1 3 ?_ step362602
  decide +kernel

theorem step278295 : Forces 13 101 13 [1,7,6,0,4,11,9,0,10,12,2,3] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step190485 : Forces 13 101 12 [1,7,6,0,4,11,9,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step278292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step278293⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278294⟩, True.intro⟩, step278295⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278296 : Forces 13 101 13 [1,7,6,0,4,0,9,11,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step278297 : Forces 13 101 13 [1,7,6,12,4,0,9,11,10,0,2,3] [] Required := by
  refine collision 0 5 6 9 30 ?_
  decide +kernel

theorem step278298 : Forces 13 101 13 [1,7,6,0,4,12,9,11,10,0,2,3] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step278299 : Forces 13 101 13 [1,7,6,0,4,0,9,11,10,12,2,3] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step190486 : Forces 13 101 12 [1,7,6,0,4,0,9,11,10,0,2,3] [] Required := by
  refine splitGap ?_ step278296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step278297⟩, True.intro⟩, step278298⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278299⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190487 : Forces 13 101 12 [1,7,6,0,4,0,9,0,10,11,2,3] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step119625 : Forces 13 101 11 [1,7,6,0,4,0,9,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step190483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step190484⟩, True.intro⟩, step190485⟩, True.intro⟩, step190486⟩, True.intro⟩, step190487⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119626 : Forces 13 101 11 [1,7,6,0,4,0,9,0,0,10,2,3] [] Required := by
  refine priced 5 [(1,p 0x2e990838f18c5162106),(1,p 0x9a2420e3463142908)] ?_
  decide +kernel

theorem step64961 : Forces 13 101 10 [1,7,6,0,4,0,9,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step119621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119622⟩, True.intro⟩, step119623⟩, True.intro⟩, step119624⟩, step119625⟩, step119626⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119627 : Forces 13 101 11 [1,7,6,0,4,0,0,9,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831478a41852082902),(1,p 0x32c92941344731468841842082102),(1,p 0x3299294113c63142908)] ?_
  decide +kernel

theorem step119628 : Forces 13 101 11 [1,7,6,10,4,0,0,9,0,0,2,3] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step119629 : Forces 13 101 11 [1,7,6,0,4,10,0,9,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step190488 : Forces 13 101 12 [1,7,6,0,4,0,10,9,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step190489 : Forces 13 101 12 [1,7,6,11,4,0,10,9,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step278300 : Forces 13 101 13 [1,7,6,0,4,11,10,9,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step278301 : Forces 13 101 13 [1,7,6,12,4,11,10,9,0,0,2,3] [] Required := by
  refine collision 0 5 5 8 30 ?_
  decide +kernel

theorem step278302 : Forces 13 101 13 [1,7,6,0,4,11,10,9,12,0,2,3] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step278303 : Forces 13 101 13 [1,7,6,0,4,11,10,9,0,12,2,3] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step190490 : Forces 13 101 12 [1,7,6,0,4,11,10,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step278300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step278301⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278302⟩, step278303⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278304 : Forces 13 101 13 [1,7,6,0,4,0,10,9,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step278305 : Forces 13 101 13 [1,7,6,12,4,0,10,9,11,0,2,3] [] Required := by
  refine collision 0 5 6 9 30 ?_
  decide +kernel

theorem step435306 : Forces 13 101 16 [1,7,6,0,4,12,10,9,11,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step435307 : Forces 13 101 16 [1,7,6,15,4,12,10,9,11,0,2,3] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step435308 : Forces 13 101 16 [1,7,6,0,4,12,10,9,11,15,2,3] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step410924 : Forces 13 101 15 [1,7,6,0,4,12,10,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step435306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step435307⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435308⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362603 : Forces 13 101 14 [1,7,6,0,4,12,10,9,11,0,2,3] [] Required := by
  refine advance 0 3 ?_ step410924
  decide +kernel

theorem step278306 : Forces 13 101 13 [1,7,6,0,4,12,10,9,11,0,2,3] [] Required := by
  refine advance 1 3 ?_ step362603
  decide +kernel

theorem step278307 : Forces 13 101 13 [1,7,6,0,4,0,10,9,11,12,2,3] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step190491 : Forces 13 101 12 [1,7,6,0,4,0,10,9,11,0,2,3] [] Required := by
  refine splitGap ?_ step278304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step278305⟩, True.intro⟩, step278306⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278307⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190492 : Forces 13 101 12 [1,7,6,0,4,0,10,9,0,11,2,3] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step119630 : Forces 13 101 11 [1,7,6,0,4,0,10,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step190488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step190489⟩, True.intro⟩, step190490⟩, True.intro⟩, True.intro⟩, step190491⟩, step190492⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190493 : Forces 13 101 12 [1,7,6,0,4,0,0,9,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step190494 : Forces 13 101 12 [1,7,6,11,4,0,0,9,10,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step278308 : Forces 13 101 13 [1,7,6,0,4,11,0,9,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step278309 : Forces 13 101 13 [1,7,6,12,4,11,0,9,10,0,2,3] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step445591 : Forces 13 101 17 [1,7,6,0,4,11,12,9,10,0,2,3] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step445592 : Forces 13 101 17 [1,7,6,16,4,11,12,9,10,0,2,3] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step445593 : Forces 13 101 17 [1,7,6,0,4,11,12,9,10,16,2,3] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step435309 : Forces 13 101 16 [1,7,6,0,4,11,12,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step445591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445592⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445593⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410925 : Forces 13 101 15 [1,7,6,0,4,11,12,9,10,0,2,3] [] Required := by
  refine advance 4 6 ?_ step435309
  decide +kernel

theorem step362604 : Forces 13 101 14 [1,7,6,0,4,11,12,9,10,0,2,3] [] Required := by
  refine advance 0 3 ?_ step410925
  decide +kernel

theorem step278310 : Forces 13 101 13 [1,7,6,0,4,11,12,9,10,0,2,3] [] Required := by
  refine advance 1 3 ?_ step362604
  decide +kernel

theorem step278311 : Forces 13 101 13 [1,7,6,0,4,11,0,9,10,12,2,3] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step190495 : Forces 13 101 12 [1,7,6,0,4,11,0,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step278308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step278309⟩, True.intro⟩, True.intro⟩, step278310⟩, True.intro⟩, True.intro⟩, step278311⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278312 : Forces 13 101 13 [1,7,6,0,4,0,11,9,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step278313 : Forces 13 101 13 [1,7,6,12,4,0,11,9,10,0,2,3] [] Required := by
  refine collision 0 5 6 9 30 ?_
  decide +kernel

theorem step435310 : Forces 13 101 16 [1,7,6,0,4,12,11,9,10,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step435311 : Forces 13 101 16 [1,7,6,15,4,12,11,9,10,0,2,3] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step435312 : Forces 13 101 16 [1,7,6,0,4,12,11,9,10,15,2,3] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step410926 : Forces 13 101 15 [1,7,6,0,4,12,11,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step435310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step435311⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435312⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362605 : Forces 13 101 14 [1,7,6,0,4,12,11,9,10,0,2,3] [] Required := by
  refine advance 0 3 ?_ step410926
  decide +kernel

theorem step278314 : Forces 13 101 13 [1,7,6,0,4,12,11,9,10,0,2,3] [] Required := by
  refine advance 1 3 ?_ step362605
  decide +kernel

theorem step278315 : Forces 13 101 13 [1,7,6,0,4,0,11,9,10,12,2,3] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step190496 : Forces 13 101 12 [1,7,6,0,4,0,11,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step278312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step278313⟩, True.intro⟩, step278314⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278315⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190497 : Forces 13 101 12 [1,7,6,0,4,0,0,9,10,11,2,3] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step119631 : Forces 13 101 11 [1,7,6,0,4,0,0,9,10,0,2,3] [] Required := by
  refine splitGap ?_ step190493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step190494⟩, True.intro⟩, step190495⟩, step190496⟩, True.intro⟩, True.intro⟩, step190497⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119632 : Forces 13 101 11 [1,7,6,0,4,0,0,9,0,10,2,3] [] Required := by
  refine priced 1 [(1,p 0x4a523c63182108)] ?_
  decide +kernel

theorem step64962 : Forces 13 101 10 [1,7,6,0,4,0,0,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step119627 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119628⟩, True.intro⟩, step119629⟩, step119630⟩, True.intro⟩, step119631⟩, step119632⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119633 : Forces 13 101 11 [1,7,6,0,4,0,0,0,9,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step119634 : Forces 13 101 11 [1,7,6,10,4,0,0,0,9,0,2,3] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step119635 : Forces 13 101 11 [1,7,6,0,4,10,0,0,9,0,2,3] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step190498 : Forces 13 101 12 [1,7,6,0,4,0,10,0,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step190499 : Forces 13 101 12 [1,7,6,11,4,0,10,0,9,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step278316 : Forces 13 101 13 [1,7,6,0,4,11,10,0,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step278317 : Forces 13 101 13 [1,7,6,12,4,11,10,0,9,0,2,3] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step278318 : Forces 13 101 13 [1,7,6,0,4,11,10,12,9,0,2,3] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step278319 : Forces 13 101 13 [1,7,6,0,4,11,10,0,9,12,2,3] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step190500 : Forces 13 101 12 [1,7,6,0,4,11,10,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step278316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step278317⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278318⟩, True.intro⟩, step278319⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278320 : Forces 13 101 13 [1,7,6,0,4,0,10,11,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step278321 : Forces 13 101 13 [1,7,6,12,4,0,10,11,9,0,2,3] [] Required := by
  refine collision 0 5 6 9 30 ?_
  decide +kernel

theorem step435313 : Forces 13 101 16 [1,7,6,0,4,12,10,11,9,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step435314 : Forces 13 101 16 [1,7,6,15,4,12,10,11,9,0,2,3] [] Required := by
  refine collision 2 4 6 8 21 ?_
  decide +kernel

theorem step435315 : Forces 13 101 16 [1,7,6,0,4,12,10,11,9,15,2,3] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step410927 : Forces 13 101 15 [1,7,6,0,4,12,10,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step435313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step435314⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435315⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362606 : Forces 13 101 14 [1,7,6,0,4,12,10,11,9,0,2,3] [] Required := by
  refine advance 0 3 ?_ step410927
  decide +kernel

theorem step278322 : Forces 13 101 13 [1,7,6,0,4,12,10,11,9,0,2,3] [] Required := by
  refine advance 1 3 ?_ step362606
  decide +kernel

theorem step278323 : Forces 13 101 13 [1,7,6,0,4,0,10,11,9,12,2,3] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step190501 : Forces 13 101 12 [1,7,6,0,4,0,10,11,9,0,2,3] [] Required := by
  refine splitGap ?_ step278320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step278321⟩, True.intro⟩, step278322⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278323⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190502 : Forces 13 101 12 [1,7,6,0,4,0,10,0,9,11,2,3] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step119636 : Forces 13 101 11 [1,7,6,0,4,0,10,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step190498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step190499⟩, True.intro⟩, step190500⟩, True.intro⟩, step190501⟩, True.intro⟩, step190502⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190503 : Forces 13 101 12 [1,7,6,0,4,0,0,10,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step190504 : Forces 13 101 12 [1,7,6,11,4,0,0,10,9,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x19314918a4134c83143988),(1,p 0xc98a4934473143188),(1,p 0xc52889e318a)] ?_
  decide +kernel

theorem step278324 : Forces 13 101 13 [1,7,6,0,4,11,0,10,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step278325 : Forces 13 101 13 [1,7,6,12,4,11,0,10,9,0,2,3] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step445594 : Forces 13 101 17 [1,7,6,0,4,11,12,10,9,0,2,3] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step445595 : Forces 13 101 17 [1,7,6,16,4,11,12,10,9,0,2,3] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step445596 : Forces 13 101 17 [1,7,6,0,4,11,12,10,9,16,2,3] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step435316 : Forces 13 101 16 [1,7,6,0,4,11,12,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step445594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445595⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445596⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410928 : Forces 13 101 15 [1,7,6,0,4,11,12,10,9,0,2,3] [] Required := by
  refine advance 4 6 ?_ step435316
  decide +kernel

theorem step362607 : Forces 13 101 14 [1,7,6,0,4,11,12,10,9,0,2,3] [] Required := by
  refine advance 0 3 ?_ step410928
  decide +kernel

theorem step278326 : Forces 13 101 13 [1,7,6,0,4,11,12,10,9,0,2,3] [] Required := by
  refine advance 1 3 ?_ step362607
  decide +kernel

theorem step278327 : Forces 13 101 13 [1,7,6,0,4,11,0,10,9,12,2,3] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step190505 : Forces 13 101 12 [1,7,6,0,4,11,0,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step278324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step278325⟩, True.intro⟩, True.intro⟩, step278326⟩, True.intro⟩, True.intro⟩, step278327⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278328 : Forces 13 101 13 [1,7,6,0,4,0,11,10,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step278329 : Forces 13 101 13 [1,7,6,12,4,0,11,10,9,0,2,3] [] Required := by
  refine collision 0 5 6 9 30 ?_
  decide +kernel

theorem step435317 : Forces 13 101 16 [1,7,6,0,4,12,11,10,9,0,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step435318 : Forces 13 101 16 [1,7,6,15,4,12,11,10,9,0,2,3] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step450588 : Forces 13 101 19 [1,7,6,0,4,12,11,10,9,15,2,3] [18] Required := by
  refine priced 18 [(1,p 0x78a41852082902),(1,p 0x68841842082102),(1,p 0x2908)] ?_
  decide +kernel

theorem step450589 : Forces 13 101 19 [1,7,6,18,4,12,11,10,9,15,2,3] [] Required := by
  refine collision 2 4 8 10 24 ?_
  decide +kernel

theorem step449519 : Forces 13 101 18 [1,7,6,0,4,12,11,10,9,15,2,3] [] Required := by
  refine splitGap ?_ step450588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step450589⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step445597 : Forces 13 101 17 [1,7,6,0,4,12,11,10,9,15,2,3] [] Required := by
  refine advance 9 11 ?_ step449519
  decide +kernel

theorem step435319 : Forces 13 101 16 [1,7,6,0,4,12,11,10,9,15,2,3] [] Required := by
  refine advance 4 6 ?_ step445597
  decide +kernel

theorem step410929 : Forces 13 101 15 [1,7,6,0,4,12,11,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step435317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step435318⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435319⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362608 : Forces 13 101 14 [1,7,6,0,4,12,11,10,9,0,2,3] [] Required := by
  refine advance 0 3 ?_ step410929
  decide +kernel

theorem step278330 : Forces 13 101 13 [1,7,6,0,4,12,11,10,9,0,2,3] [] Required := by
  refine advance 1 3 ?_ step362608
  decide +kernel

theorem step278331 : Forces 13 101 13 [1,7,6,0,4,0,11,10,9,12,2,3] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step190506 : Forces 13 101 12 [1,7,6,0,4,0,11,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step278328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step278329⟩, True.intro⟩, step278330⟩, True.intro⟩, True.intro⟩, True.intro⟩, step278331⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190507 : Forces 13 101 12 [1,7,6,0,4,0,0,10,9,11,2,3] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step119637 : Forces 13 101 11 [1,7,6,0,4,0,0,10,9,0,2,3] [] Required := by
  refine splitGap ?_ step190503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step190504⟩, True.intro⟩, step190505⟩, step190506⟩, True.intro⟩, True.intro⟩, step190507⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119638 : Forces 13 101 11 [1,7,6,0,4,0,0,0,9,10,2,3] [] Required := by
  refine priced 10000 [(167,p 0x6513c731468c41862083102),(333,p 0x6513c631468c41852082902),(2333,p 0x4d13c63142908)] ?_
  decide +kernel

theorem step64963 : Forces 13 101 10 [1,7,6,0,4,0,0,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step119633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119634⟩, True.intro⟩, step119635⟩, step119636⟩, step119637⟩, True.intro⟩, step119638⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64964 : Forces 13 101 10 [1,7,6,0,4,0,0,0,0,9,2,3] [] Required := by
  refine collision 0 3 9 12 14 ?_
  decide +kernel

theorem step30669 : Forces 13 101 9 [1,7,6,0,4,0,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step64958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step64959⟩, True.intro⟩, step64960⟩, step64961⟩, step64962⟩, step64963⟩, step64964⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14048 : Forces 13 101 8 [1,7,6,0,4,0,0,0,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step30669
  decide +kernel

theorem step14049 : Forces 13 101 8 [1,0,6,7,4,0,0,0,0,0,2,3] [] Required := by
  refine priced 10001 [(57,p 0x6596574c8314418820c3162882),(28,p 0x659657448314418820c3162882),(455,p 0x659653448314418820c3162882),(85,p 0x65965344831439881cc3162882),(57,p 0x32cb29a2418a1cc4162882),(113,p 0x32ca69a2398a18c4162882),(341,p 0x196534cf18c5162882),(114,p 0x196534cf18c5122082),(57,p 0x195d344d18c50e1882)] ?_
  decide +kernel

theorem step30670 : Forces 13 101 9 [1,0,6,0,4,7,0,0,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x65965324e610728f1483162882),(1,p 0x6594d320e60e728d1083122082),(1,p 0xca69a239cc14840e1882)] ?_
  decide +kernel

theorem step119639 : Forces 13 101 11 [1,8,6,0,4,7,0,0,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32cb2992730839478a41852082902),(1,p 0x32ca6990730739468841842082102),(1,p 0x194d34473982908)] ?_
  decide +kernel

theorem step119640 : Forces 13 101 11 [1,8,6,10,4,7,0,0,0,0,2,3] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step119641 : Forces 13 101 11 [1,8,6,0,4,7,10,0,0,0,2,3] [] Required := by
  refine priced 16 [(1,p 0x19653250710830841478c41852082902),(5,p 0x174c84202108),(5,p 0x264210)] ?_
  decide +kernel

theorem step278332 : Forces 13 101 13 [1,8,6,0,4,7,0,10,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step278333 : Forces 13 101 13 [1,8,6,12,4,7,0,10,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step362609 : Forces 13 101 14 [1,8,6,0,4,7,12,10,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step362610 : Forces 13 101 14 [1,8,6,13,4,7,12,10,0,0,2,3] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step362611 : Forces 13 101 14 [1,8,6,0,4,7,12,10,13,0,2,3] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step362612 : Forces 13 101 14 [1,8,6,0,4,7,12,10,0,13,2,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step278334 : Forces 13 101 13 [1,8,6,0,4,7,12,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step362609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step362610⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362611⟩, step362612⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362613 : Forces 13 101 14 [1,8,6,0,4,7,0,10,12,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step362614 : Forces 13 101 14 [1,8,6,13,4,7,0,10,12,0,2,3] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step445598 : Forces 13 101 17 [1,8,6,0,4,7,13,10,12,0,2,3] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step445599 : Forces 13 101 17 [1,8,6,16,4,7,13,10,12,0,2,3] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step445600 : Forces 13 101 17 [1,8,6,0,4,7,13,10,12,16,2,3] [] Required := by
  refine collision 5 8 8 11 30 ?_
  decide +kernel

theorem step435320 : Forces 13 101 16 [1,8,6,0,4,7,13,10,12,0,2,3] [] Required := by
  refine splitGap ?_ step445598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445599⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445600⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410930 : Forces 13 101 15 [1,8,6,0,4,7,13,10,12,0,2,3] [] Required := by
  refine advance 0 3 ?_ step435320
  decide +kernel

theorem step362615 : Forces 13 101 14 [1,8,6,0,4,7,13,10,12,0,2,3] [] Required := by
  refine advance 1 3 ?_ step410930
  decide +kernel

theorem step362616 : Forces 13 101 14 [1,8,6,0,4,7,0,10,12,13,2,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step278335 : Forces 13 101 13 [1,8,6,0,4,7,0,10,12,0,2,3] [] Required := by
  refine splitGap ?_ step362613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step362614⟩, True.intro⟩, True.intro⟩, step362615⟩, True.intro⟩, True.intro⟩, step362616⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278336 : Forces 13 101 13 [1,8,6,0,4,7,0,10,0,12,2,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step190508 : Forces 13 101 12 [1,8,6,0,4,7,0,10,0,0,2,3] [] Required := by
  refine splitGap ?_ step278332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step278333⟩, True.intro⟩, True.intro⟩, step278334⟩, True.intro⟩, step278335⟩, step278336⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119642 : Forces 13 101 11 [1,8,6,0,4,7,0,10,0,0,2,3] [] Required := by
  refine advance 4 6 ?_ step190508
  decide +kernel

theorem step278337 : Forces 13 101 13 [1,8,6,0,4,7,0,0,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step278338 : Forces 13 101 13 [1,8,6,12,4,7,0,0,10,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step362617 : Forces 13 101 14 [1,8,6,0,4,7,12,0,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step362618 : Forces 13 101 14 [1,8,6,13,4,7,12,0,10,0,2,3] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step362619 : Forces 13 101 14 [1,8,6,0,4,7,12,13,10,0,2,3] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step362620 : Forces 13 101 14 [1,8,6,0,4,7,12,0,10,13,2,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step278339 : Forces 13 101 13 [1,8,6,0,4,7,12,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step362617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step362618⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362619⟩, True.intro⟩, step362620⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362621 : Forces 13 101 14 [1,8,6,0,4,7,0,12,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step362622 : Forces 13 101 14 [1,8,6,13,4,7,0,12,10,0,2,3] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step445601 : Forces 13 101 17 [1,8,6,0,4,7,13,12,10,0,2,3] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step445602 : Forces 13 101 17 [1,8,6,16,4,7,13,12,10,0,2,3] [] Required := by
  refine collision 2 4 7 9 22 ?_
  decide +kernel

theorem step449520 : Forces 13 101 18 [1,8,6,0,4,7,13,12,10,16,2,3] [17] Required := by
  refine priced 18 [(1,p 0x78a41852082902),(1,p 0x68841842082102),(1,p 0x2908)] ?_
  decide +kernel

theorem step449521 : Forces 13 101 18 [1,8,6,17,4,7,13,12,10,16,2,3] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step445603 : Forces 13 101 17 [1,8,6,0,4,7,13,12,10,16,2,3] [] Required := by
  refine splitGap ?_ step449520 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449521⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step435321 : Forces 13 101 16 [1,8,6,0,4,7,13,12,10,0,2,3] [] Required := by
  refine splitGap ?_ step445601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step445602⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445603⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410931 : Forces 13 101 15 [1,8,6,0,4,7,13,12,10,0,2,3] [] Required := by
  refine advance 0 3 ?_ step435321
  decide +kernel

theorem step362623 : Forces 13 101 14 [1,8,6,0,4,7,13,12,10,0,2,3] [] Required := by
  refine advance 1 3 ?_ step410931
  decide +kernel

theorem step362624 : Forces 13 101 14 [1,8,6,0,4,7,0,12,10,13,2,3] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step278340 : Forces 13 101 13 [1,8,6,0,4,7,0,12,10,0,2,3] [] Required := by
  refine splitGap ?_ step362621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step362622⟩, True.intro⟩, True.intro⟩, step362623⟩, True.intro⟩, True.intro⟩, step362624⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278341 : Forces 13 101 13 [1,8,6,0,4,7,0,0,10,12,2,3] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step190509 : Forces 13 101 12 [1,8,6,0,4,7,0,0,10,0,2,3] [] Required := by
  refine splitGap ?_ step278337 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step278338⟩, True.intro⟩, True.intro⟩, step278339⟩, step278340⟩, True.intro⟩, step278341⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119643 : Forces 13 101 11 [1,8,6,0,4,7,0,0,10,0,2,3] [] Required := by
  refine advance 4 6 ?_ step190509
  decide +kernel

theorem step119644 : Forces 13 101 11 [1,8,6,0,4,7,0,0,0,10,2,3] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step64965 : Forces 13 101 10 [1,8,6,0,4,7,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step119639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step119640⟩, True.intro⟩, True.intro⟩, step119641⟩, step119642⟩, step119643⟩, step119644⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30671 : Forces 13 101 9 [1,8,6,0,4,7,0,0,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step64965
  decide +kernel

theorem step30672 : Forces 13 101 9 [1,0,6,8,4,7,0,0,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x196594c939841ca1ce4162882),(1,p 0xcb29a641cc1ce5122082),(1,p 0x6534d11ce60e1882)] ?_
  decide +kernel

theorem step64966 : Forces 13 101 10 [1,0,6,0,4,7,8,0,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f1483162882),(1,p 0x19653250710830d1083122082),(1,p 0x329a6420e14840e1882)] ?_
  decide +kernel

theorem step64967 : Forces 13 101 10 [1,9,6,0,4,7,8,0,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step64968 : Forces 13 101 10 [1,0,6,9,4,7,8,0,0,0,2,3] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step64969 : Forces 13 101 10 [1,0,6,0,4,7,8,9,0,0,2,3] [] Required := by
  refine priced 10001 [(1667,p 0x657252812938d14830e1882),(555,p 0x32992940b10830e1882),(556,p 0x25290a1082)] ?_
  decide +kernel

theorem step119645 : Forces 13 101 11 [1,0,6,0,4,7,8,0,9,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step119646 : Forces 13 101 11 [1,10,6,0,4,7,8,0,9,0,2,3] [] Required := by
  refine collision 0 2 4 6 11 ?_
  decide +kernel

theorem step119647 : Forces 13 101 11 [1,0,6,10,4,7,8,0,9,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step119648 : Forces 13 101 11 [1,0,6,0,4,7,8,10,9,0,2,3] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step119649 : Forces 13 101 11 [1,0,6,0,4,7,8,0,9,10,2,3] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step64970 : Forces 13 101 10 [1,0,6,0,4,7,8,0,9,0,2,3] [] Required := by
  refine splitGap ?_ step119645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step119646⟩, True.intro⟩, step119647⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119648⟩, True.intro⟩, step119649⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64971 : Forces 13 101 10 [1,0,6,0,4,7,8,0,0,9,2,3] [] Required := by
  refine collision 4 6 9 11 11 ?_
  decide +kernel

theorem step30673 : Forces 13 101 9 [1,0,6,0,4,7,8,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step64966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64967⟩, True.intro⟩, step64968⟩, True.intro⟩, True.intro⟩, True.intro⟩, step64969⟩, step64970⟩, step64971⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64972 : Forces 13 101 10 [1,0,6,0,4,7,0,8,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step278342 : Forces 13 101 13 [1,9,6,0,4,7,0,8,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step278343 : Forces 13 101 13 [1,9,6,12,4,7,0,8,0,0,2,3] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step362625 : Forces 13 101 14 [1,9,6,0,4,7,12,8,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step362626 : Forces 13 101 14 [1,9,6,13,4,7,12,8,0,0,2,3] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step410932 : Forces 13 101 15 [1,9,6,0,4,7,12,8,13,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step410933 : Forces 13 101 15 [1,9,6,14,4,7,12,8,13,0,2,3] [] Required := by
  refine collision 1 5 6 9 33 ?_
  decide +kernel

theorem step410934 : Forces 13 101 15 [1,9,6,0,4,7,12,8,13,14,2,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step362627 : Forces 13 101 14 [1,9,6,0,4,7,12,8,13,0,2,3] [] Required := by
  refine splitGap ?_ step410932 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step410933⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410934⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362628 : Forces 13 101 14 [1,9,6,0,4,7,12,8,0,13,2,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step278344 : Forces 13 101 13 [1,9,6,0,4,7,12,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step362625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step362626⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362627⟩, step362628⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362629 : Forces 13 101 14 [1,9,6,0,4,7,0,8,12,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step362630 : Forces 13 101 14 [1,9,6,13,4,7,0,8,12,0,2,3] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step362631 : Forces 13 101 14 [1,9,6,0,4,7,13,8,12,0,2,3] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step362632 : Forces 13 101 14 [1,9,6,0,4,7,0,8,12,13,2,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step278345 : Forces 13 101 13 [1,9,6,0,4,7,0,8,12,0,2,3] [] Required := by
  refine splitGap ?_ step362629 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step362630⟩, True.intro⟩, True.intro⟩, step362631⟩, True.intro⟩, True.intro⟩, step362632⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278346 : Forces 13 101 13 [1,9,6,0,4,7,0,8,0,12,2,3] [] Required := by
  refine priced 1 [(1,p 0x12948739c2108)] ?_
  decide +kernel

theorem step190510 : Forces 13 101 12 [1,9,6,0,4,7,0,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step278342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step278343⟩, True.intro⟩, True.intro⟩, step278344⟩, True.intro⟩, step278345⟩, step278346⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119650 : Forces 13 101 11 [1,9,6,0,4,7,0,8,0,0,2,3] [] Required := by
  refine advance 4 6 ?_ step190510
  decide +kernel

theorem step64973 : Forces 13 101 10 [1,9,6,0,4,7,0,8,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step119650
  decide +kernel

theorem step64974 : Forces 13 101 10 [1,0,6,9,4,7,0,8,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step119651 : Forces 13 101 11 [1,0,6,0,4,7,9,8,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f1483162882),(1,p 0x659252812938d1083122082),(1,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step119652 : Forces 13 101 11 [1,10,6,0,4,7,9,8,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step119653 : Forces 13 101 11 [1,0,6,10,4,7,9,8,0,0,2,3] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step119654 : Forces 13 101 11 [1,0,6,0,4,7,9,8,10,0,2,3] [] Required := by
  refine priced 10000 [(909,p 0x326292314816a38f1883162882),(1364,p 0xa1082)] ?_
  decide +kernel

theorem step119655 : Forces 13 101 11 [1,0,6,0,4,7,9,8,0,10,2,3] [] Required := by
  refine priced 10000 [(357,p 0x64c4a0624e25261292911c83162882),(1429,p 0xa92940b10830e1882),(357,p 0x992940b10830e1882)] ?_
  decide +kernel

theorem step64975 : Forces 13 101 10 [1,0,6,0,4,7,9,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step119651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step119652⟩, True.intro⟩, step119653⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119654⟩, step119655⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119656 : Forces 13 101 11 [1,0,6,0,4,7,0,8,9,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step119657 : Forces 13 101 11 [1,10,6,0,4,7,0,8,9,0,2,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step119658 : Forces 13 101 11 [1,0,6,10,4,7,0,8,9,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x64c52462904c939841ca1ce4162882),(1,p 0x1931492641cc1ce5122082),(1,p 0x18a5111ce60e1882)] ?_
  decide +kernel

theorem step119659 : Forces 13 101 11 [1,0,6,0,4,7,10,8,9,0,2,3] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step119660 : Forces 13 101 11 [1,0,6,0,4,7,0,8,9,10,2,3] [] Required := by
  refine priced 10 [(1,p 0x1320e610728d1883122082),(1,p 0x10738910830e1882),(1,p 0x39ce)] ?_
  decide +kernel

theorem step64976 : Forces 13 101 10 [1,0,6,0,4,7,0,8,9,0,2,3] [] Required := by
  refine splitGap ?_ step119656 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step119657⟩, True.intro⟩, step119658⟩, True.intro⟩, True.intro⟩, step119659⟩, True.intro⟩, True.intro⟩, step119660⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64977 : Forces 13 101 10 [1,0,6,0,4,7,0,8,0,9,2,3] [] Required := by
  refine collision 4 6 9 11 11 ?_
  decide +kernel

theorem step30674 : Forces 13 101 9 [1,0,6,0,4,7,0,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step64972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64973⟩, True.intro⟩, step64974⟩, True.intro⟩, True.intro⟩, step64975⟩, True.intro⟩, step64976⟩, step64977⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64978 : Forces 13 101 10 [1,0,6,0,4,7,0,0,8,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step278347 : Forces 13 101 13 [1,9,6,0,4,7,0,0,8,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step278348 : Forces 13 101 13 [1,9,6,12,4,7,0,0,8,0,2,3] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step362633 : Forces 13 101 14 [1,9,6,0,4,7,12,0,8,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step362634 : Forces 13 101 14 [1,9,6,13,4,7,12,0,8,0,2,3] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step410935 : Forces 13 101 15 [1,9,6,0,4,7,12,13,8,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step410936 : Forces 13 101 15 [1,9,6,14,4,7,12,13,8,0,2,3] [] Required := by
  refine collision 1 5 6 9 33 ?_
  decide +kernel

theorem step410937 : Forces 13 101 15 [1,9,6,0,4,7,12,13,8,14,2,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step362635 : Forces 13 101 14 [1,9,6,0,4,7,12,13,8,0,2,3] [] Required := by
  refine splitGap ?_ step410935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step410936⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410937⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362636 : Forces 13 101 14 [1,9,6,0,4,7,12,0,8,13,2,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step278349 : Forces 13 101 13 [1,9,6,0,4,7,12,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step362633 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step362634⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362635⟩, True.intro⟩, step362636⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362637 : Forces 13 101 14 [1,9,6,0,4,7,0,12,8,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step362638 : Forces 13 101 14 [1,9,6,13,4,7,0,12,8,0,2,3] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step362639 : Forces 13 101 14 [1,9,6,0,4,7,13,12,8,0,2,3] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step362640 : Forces 13 101 14 [1,9,6,0,4,7,0,12,8,13,2,3] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step278350 : Forces 13 101 13 [1,9,6,0,4,7,0,12,8,0,2,3] [] Required := by
  refine splitGap ?_ step362637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step362638⟩, True.intro⟩, True.intro⟩, step362639⟩, True.intro⟩, True.intro⟩, step362640⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step278351 : Forces 13 101 13 [1,9,6,0,4,7,0,0,8,12,2,3] [] Required := by
  refine priced 1 [(1,p 0x44739c2108)] ?_
  decide +kernel

theorem step190511 : Forces 13 101 12 [1,9,6,0,4,7,0,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step278347 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step278348⟩, True.intro⟩, True.intro⟩, step278349⟩, step278350⟩, True.intro⟩, step278351⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119661 : Forces 13 101 11 [1,9,6,0,4,7,0,0,8,0,2,3] [] Required := by
  refine advance 4 6 ?_ step190511
  decide +kernel

theorem step64979 : Forces 13 101 10 [1,9,6,0,4,7,0,0,8,0,2,3] [] Required := by
  refine advance 0 2 ?_ step119661
  decide +kernel

theorem step64980 : Forces 13 101 10 [1,0,6,9,4,7,0,0,8,0,2,3] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step119662 : Forces 13 101 11 [1,0,6,0,4,7,9,0,8,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step119663 : Forces 13 101 11 [1,10,6,0,4,7,9,0,8,0,2,3] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step119664 : Forces 13 101 11 [1,0,6,10,4,7,9,0,8,0,2,3] [] Required := by
  refine collision 2 4 5 7 16 ?_
  decide +kernel

theorem step119665 : Forces 13 101 11 [1,0,6,0,4,7,9,10,8,0,2,3] [] Required := by
  refine priced 10000 [(909,p 0x326292314816a38f1883162882),(1364,p 0xa1082)] ?_
  decide +kernel

theorem step119666 : Forces 13 101 11 [1,0,6,0,4,7,9,0,8,10,2,3] [] Required := by
  refine collision 4 7 8 11 20 ?_
  decide +kernel

theorem step64981 : Forces 13 101 10 [1,0,6,0,4,7,9,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step119662 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step119663⟩, True.intro⟩, step119664⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119665⟩, True.intro⟩, step119666⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119667 : Forces 13 101 11 [1,0,6,0,4,7,0,9,8,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step119668 : Forces 13 101 11 [1,10,6,0,4,7,0,9,8,0,2,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step119669 : Forces 13 101 11 [1,0,6,10,4,7,0,9,8,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x64c52462904c939841ca1ce4162882),(1,p 0x1931492641cc1ce5122082),(1,p 0x18a5111ce60e1882)] ?_
  decide +kernel

theorem step119670 : Forces 13 101 11 [1,0,6,0,4,7,10,9,8,0,2,3] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step119671 : Forces 13 101 11 [1,0,6,0,4,7,0,9,8,10,2,3] [] Required := by
  refine priced 10 [(1,p 0x1320e610728d1883122082),(1,p 0x10738910830e1882),(1,p 0x39ce)] ?_
  decide +kernel

theorem step64982 : Forces 13 101 10 [1,0,6,0,4,7,0,9,8,0,2,3] [] Required := by
  refine splitGap ?_ step119667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step119668⟩, True.intro⟩, step119669⟩, True.intro⟩, True.intro⟩, step119670⟩, True.intro⟩, True.intro⟩, step119671⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64983 : Forces 13 101 10 [1,0,6,0,4,7,0,0,8,9,2,3] [] Required := by
  refine collision 4 6 9 11 11 ?_
  decide +kernel

theorem step30675 : Forces 13 101 9 [1,0,6,0,4,7,0,0,8,0,2,3] [] Required := by
  refine splitGap ?_ step64978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64979⟩, True.intro⟩, step64980⟩, True.intro⟩, True.intro⟩, step64981⟩, step64982⟩, True.intro⟩, step64983⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30676 : Forces 13 101 9 [1,0,6,0,4,7,0,0,0,8,2,3] [] Required := by
  refine priced 10001 [(102,p 0x1965320e60e728d1883162882),(1735,p 0x194d120e60e728d14830e1882),(306,p 0x9a239ce10840e1882),(102,p 0x4d11ce70e1882),(306,p 0x111ce70a1082),(1531,p 0x4210)] ?_
  decide +kernel

theorem step14050 : Forces 13 101 8 [1,0,6,0,4,7,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step30670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30671⟩, True.intro⟩, step30672⟩, True.intro⟩, True.intro⟩, step30673⟩, step30674⟩, step30675⟩, step30676⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
