import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step56574 : Forces 13 101 10 [1,5,0,0,2,0,8,0,0,0,3,4] [9] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step108640 : Forces 13 101 11 [1,5,9,0,2,0,8,0,0,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step108641 : Forces 13 101 11 [1,5,9,10,2,0,8,0,0,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step108642 : Forces 13 101 11 [1,5,9,0,2,10,8,0,0,0,3,4] [] Required := by
  refine priced 9999 [(476,p 0x19653250710830841478c41852082902),(2381,p 0x6534c841c2908)] ?_
  decide +kernel

theorem step175211 : Forces 13 101 12 [1,5,9,0,2,0,8,10,0,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step175212 : Forces 13 101 12 [1,5,9,11,2,0,8,10,0,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step175213 : Forces 13 101 12 [1,5,9,0,2,11,8,10,0,0,3,4] [] Required := by
  refine priced 2 [(1,p 0x174c94a02908)] ?_
  decide +kernel

theorem step263278 : Forces 13 101 13 [1,5,9,0,2,0,8,10,11,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step263279 : Forces 13 101 13 [1,5,9,12,2,0,8,10,11,0,3,4] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step263280 : Forces 13 101 13 [1,5,9,0,2,12,8,10,11,0,3,4] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step263281 : Forces 13 101 13 [1,5,9,0,2,0,8,10,11,12,3,4] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step175214 : Forces 13 101 12 [1,5,9,0,2,0,8,10,11,0,3,4] [] Required := by
  refine splitGap ?_ step263278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step263279⟩, True.intro⟩, step263280⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263281⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175215 : Forces 13 101 12 [1,5,9,0,2,0,8,10,0,11,3,4] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step108643 : Forces 13 101 11 [1,5,9,0,2,0,8,10,0,0,3,4] [] Required := by
  refine splitGap ?_ step175211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175212⟩, True.intro⟩, step175213⟩, True.intro⟩, True.intro⟩, step175214⟩, step175215⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175216 : Forces 13 101 12 [1,5,9,0,2,0,8,0,10,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step175217 : Forces 13 101 12 [1,5,9,11,2,0,8,0,10,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step263282 : Forces 13 101 13 [1,5,9,0,2,11,8,0,10,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step263283 : Forces 13 101 13 [1,5,9,12,2,11,8,0,10,0,3,4] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step444806 : Forces 13 101 17 [1,5,9,0,2,11,8,12,10,0,3,4] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444807 : Forces 13 101 17 [1,5,9,16,2,11,8,12,10,0,3,4] [] Required := by
  refine collision 1 4 6 9 30 ?_
  decide +kernel

theorem step444808 : Forces 13 101 17 [1,5,9,0,2,11,8,12,10,16,3,4] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step433069 : Forces 13 101 16 [1,5,9,0,2,11,8,12,10,0,3,4] [] Required := by
  refine splitGap ?_ step444806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444807⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444808⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step406132 : Forces 13 101 15 [1,5,9,0,2,11,8,12,10,0,3,4] [] Required := by
  refine advance 0 3 ?_ step433069
  decide +kernel

theorem step353580 : Forces 13 101 14 [1,5,9,0,2,11,8,12,10,0,3,4] [] Required := by
  refine advance 1 3 ?_ step406132
  decide +kernel

theorem step263284 : Forces 13 101 13 [1,5,9,0,2,11,8,12,10,0,3,4] [] Required := by
  refine advance 4 6 ?_ step353580
  decide +kernel

theorem step263285 : Forces 13 101 13 [1,5,9,0,2,11,8,0,10,12,3,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step175218 : Forces 13 101 12 [1,5,9,0,2,11,8,0,10,0,3,4] [] Required := by
  refine splitGap ?_ step263282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step263283⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263284⟩, True.intro⟩, step263285⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263286 : Forces 13 101 13 [1,5,9,0,2,0,8,11,10,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step263287 : Forces 13 101 13 [1,5,9,12,2,0,8,11,10,0,3,4] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step263288 : Forces 13 101 13 [1,5,9,0,2,12,8,11,10,0,3,4] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step263289 : Forces 13 101 13 [1,5,9,0,2,0,8,11,10,12,3,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step175219 : Forces 13 101 12 [1,5,9,0,2,0,8,11,10,0,3,4] [] Required := by
  refine splitGap ?_ step263286 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step263287⟩, True.intro⟩, step263288⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263289⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175220 : Forces 13 101 12 [1,5,9,0,2,0,8,0,10,11,3,4] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step108644 : Forces 13 101 11 [1,5,9,0,2,0,8,0,10,0,3,4] [] Required := by
  refine splitGap ?_ step175216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175217⟩, True.intro⟩, step175218⟩, True.intro⟩, step175219⟩, True.intro⟩, step175220⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108645 : Forces 13 101 11 [1,5,9,0,2,0,8,0,0,10,3,4] [] Required := by
  refine priced 2 [(1,p 0xaa2420e3463142908)] ?_
  decide +kernel

theorem step56575 : Forces 13 101 10 [1,5,9,0,2,0,8,0,0,0,3,4] [] Required := by
  refine splitGap ?_ step108640 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step108641⟩, True.intro⟩, step108642⟩, True.intro⟩, step108643⟩, step108644⟩, step108645⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56576 : Forces 13 101 10 [1,5,0,9,2,0,8,0,0,0,3,4] [] Required := by
  refine priced 10001 [(92,p 0x32cb25a0e4c9314418834518828c2),(91,p 0x32cb2520e44831441882c518828c2),(918,p 0x32cae4a0e44831439882c518828c2),(367,p 0x5d321081a318a)] ?_
  decide +kernel

theorem step108646 : Forces 13 101 11 [1,5,0,0,2,9,8,0,0,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step108647 : Forces 13 101 11 [1,5,10,0,2,9,8,0,0,0,3,4] [] Required := by
  refine priced 9999 [(476,p 0x19653250710830841478c41852082902),(2381,p 0x6534c841c2908)] ?_
  decide +kernel

theorem step108648 : Forces 13 101 11 [1,5,0,10,2,9,8,0,0,0,3,4] [] Required := by
  refine priced 10002 [(175,p 0x196592d07128309414420834618830c2),(878,p 0xcb2b928388418420a2c518828c2),(526,p 0xba64210)] ?_
  decide +kernel

theorem step263290 : Forces 13 101 13 [1,5,0,0,2,9,8,10,0,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step263291 : Forces 13 101 13 [1,5,12,0,2,9,8,10,0,0,3,4] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step263292 : Forces 13 101 13 [1,5,0,12,2,9,8,10,0,0,3,4] [] Required := by
  refine priced 9999 [(645,p 0x65931281693894984a4a34618830c2),(645,p 0xca64a501c318818c2),(323,p 0x6494a418c6)] ?_
  decide +kernel

theorem step353581 : Forces 13 101 14 [1,5,0,0,2,9,8,10,12,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step353582 : Forces 13 101 14 [1,5,13,0,2,9,8,10,12,0,3,4] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step353583 : Forces 13 101 14 [1,5,0,13,2,9,8,10,12,0,3,4] [] Required := by
  refine priced 11 [(1,p 0xc98a48c520528e34618828c2)] ?_
  decide +kernel

theorem step406133 : Forces 13 101 15 [1,5,0,0,2,9,8,10,12,13,3,4] [14] Required := by
  refine priced 18 [(1,p 0xf2c518828c2),(1,p 0xd24418820c2),(1,p 0xb1c318818c2)] ?_
  decide +kernel

theorem step406134 : Forces 13 101 15 [1,5,14,0,2,9,8,10,12,13,3,4] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step406135 : Forces 13 101 15 [1,5,0,14,2,9,8,10,12,13,3,4] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step353584 : Forces 13 101 14 [1,5,0,0,2,9,8,10,12,13,3,4] [] Required := by
  refine splitGap ?_ step406133 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406134⟩, step406135⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263293 : Forces 13 101 13 [1,5,0,0,2,9,8,10,12,0,3,4] [] Required := by
  refine splitGap ?_ step353581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353582⟩, step353583⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353584⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263294 : Forces 13 101 13 [1,5,0,0,2,9,8,10,0,12,3,4] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step175221 : Forces 13 101 12 [1,5,0,0,2,9,8,10,0,0,3,4] [] Required := by
  refine splitGap ?_ step263290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263291⟩, step263292⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263293⟩, step263294⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108649 : Forces 13 101 11 [1,5,0,0,2,9,8,10,0,0,3,4] [] Required := by
  refine advance 4 6 ?_ step175221
  decide +kernel

theorem step263295 : Forces 13 101 13 [1,5,0,0,2,9,8,0,10,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step263296 : Forces 13 101 13 [1,5,12,0,2,9,8,0,10,0,3,4] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step353585 : Forces 13 101 14 [1,5,0,12,2,9,8,0,10,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step353586 : Forces 13 101 14 [1,5,13,12,2,9,8,0,10,0,3,4] [] Required := by
  refine collision 0 3 4 7 19 ?_
  decide +kernel

theorem step353587 : Forces 13 101 14 [1,5,0,12,2,9,8,13,10,0,3,4] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step353588 : Forces 13 101 14 [1,5,0,12,2,9,8,0,10,13,3,4] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step263297 : Forces 13 101 13 [1,5,0,12,2,9,8,0,10,0,3,4] [] Required := by
  refine splitGap ?_ step353585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353586⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353587⟩, True.intro⟩, step353588⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353589 : Forces 13 101 14 [1,5,0,0,2,9,8,12,10,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step353590 : Forces 13 101 14 [1,5,13,0,2,9,8,12,10,0,3,4] [] Required := by
  refine collision 0 3 4 7 19 ?_
  decide +kernel

theorem step406136 : Forces 13 101 15 [1,5,0,13,2,9,8,12,10,0,3,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step406137 : Forces 13 101 15 [1,5,14,13,2,9,8,12,10,0,3,4] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step406138 : Forces 13 101 15 [1,5,0,13,2,9,8,12,10,14,3,4] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step353591 : Forces 13 101 14 [1,5,0,13,2,9,8,12,10,0,3,4] [] Required := by
  refine splitGap ?_ step406136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406137⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406138⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353592 : Forces 13 101 14 [1,5,0,0,2,9,8,12,10,13,3,4] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step263298 : Forces 13 101 13 [1,5,0,0,2,9,8,12,10,0,3,4] [] Required := by
  refine splitGap ?_ step353589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353590⟩, step353591⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353592⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263299 : Forces 13 101 13 [1,5,0,0,2,9,8,0,10,12,3,4] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step175222 : Forces 13 101 12 [1,5,0,0,2,9,8,0,10,0,3,4] [] Required := by
  refine splitGap ?_ step263295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263296⟩, step263297⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263298⟩, True.intro⟩, step263299⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108650 : Forces 13 101 11 [1,5,0,0,2,9,8,0,10,0,3,4] [] Required := by
  refine advance 4 6 ?_ step175222
  decide +kernel

theorem step108651 : Forces 13 101 11 [1,5,0,0,2,9,8,0,0,10,3,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step56577 : Forces 13 101 10 [1,5,0,0,2,9,8,0,0,0,3,4] [] Required := by
  refine splitGap ?_ step108646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108647⟩, step108648⟩, True.intro⟩, True.intro⟩, True.intro⟩, step108649⟩, step108650⟩, step108651⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108652 : Forces 13 101 11 [1,5,0,0,2,0,8,9,0,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step175223 : Forces 13 101 12 [1,5,10,0,2,0,8,9,0,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step175224 : Forces 13 101 12 [1,5,10,11,2,0,8,9,0,0,3,4] [] Required := by
  refine priced 10 [(1,p 0xcb24a50252722398a),(1,p 0xcaa4a50252722398a)] ?_
  decide +kernel

theorem step175225 : Forces 13 101 12 [1,5,10,0,2,11,8,9,0,0,3,4] [] Required := by
  refine priced 2 [(1,p 0x174c94a02908)] ?_
  decide +kernel

theorem step263300 : Forces 13 101 13 [1,5,10,0,2,0,8,9,11,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step263301 : Forces 13 101 13 [1,5,10,12,2,0,8,9,11,0,3,4] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step263302 : Forces 13 101 13 [1,5,10,0,2,12,8,9,11,0,3,4] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step263303 : Forces 13 101 13 [1,5,10,0,2,0,8,9,11,12,3,4] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step175226 : Forces 13 101 12 [1,5,10,0,2,0,8,9,11,0,3,4] [] Required := by
  refine splitGap ?_ step263300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step263301⟩, True.intro⟩, step263302⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263303⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263304 : Forces 13 101 13 [1,5,10,0,2,0,8,9,0,11,3,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step263305 : Forces 13 101 13 [1,5,10,12,2,0,8,9,0,11,3,4] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step263306 : Forces 13 101 13 [1,5,10,0,2,12,8,9,0,11,3,4] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step353593 : Forces 13 101 14 [1,5,10,0,2,0,8,9,12,11,3,4] [13] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step353594 : Forces 13 101 14 [1,5,10,13,2,0,8,9,12,11,3,4] [] Required := by
  refine collision 1 5 8 12 30 ?_
  decide +kernel

theorem step353595 : Forces 13 101 14 [1,5,10,0,2,13,8,9,12,11,3,4] [] Required := by
  refine collision 5 8 8 12 30 ?_
  decide +kernel

theorem step263307 : Forces 13 101 13 [1,5,10,0,2,0,8,9,12,11,3,4] [] Required := by
  refine splitGap ?_ step353593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step353594⟩, True.intro⟩, step353595⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175227 : Forces 13 101 12 [1,5,10,0,2,0,8,9,0,11,3,4] [] Required := by
  refine splitGap ?_ step263304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step263305⟩, True.intro⟩, step263306⟩, True.intro⟩, True.intro⟩, step263307⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108653 : Forces 13 101 11 [1,5,10,0,2,0,8,9,0,0,3,4] [] Required := by
  refine splitGap ?_ step175223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175224⟩, True.intro⟩, step175225⟩, True.intro⟩, True.intro⟩, step175226⟩, step175227⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175228 : Forces 13 101 12 [1,5,0,10,2,0,8,9,0,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step175229 : Forces 13 101 12 [1,5,11,10,2,0,8,9,0,0,3,4] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step175230 : Forces 13 101 12 [1,5,0,10,2,11,8,9,0,0,3,4] [] Required := by
  refine priced 10001 [(667,p 0x32c98940a49c4a4c34518828c2),(333,p 0x1964b4a04a4e34518828c2),(667,p 0x5294)] ?_
  decide +kernel

theorem step175231 : Forces 13 101 12 [1,5,0,10,2,0,8,9,11,0,3,4] [] Required := by
  refine priced 9997 [(357,p 0xc98a48c5205a8e4c9314418834518828c2),(179,p 0xc98a48c520528e44831439882c518828c2),(535,p 0x64c5245a9044831439882c518828c2)] ?_
  decide +kernel

theorem step353596 : Forces 13 101 14 [1,5,0,10,2,0,8,9,0,11,3,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step353597 : Forces 13 101 14 [1,5,13,10,2,0,8,9,0,11,3,4] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step353598 : Forces 13 101 14 [1,5,0,10,2,13,8,9,0,11,3,4] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step353599 : Forces 13 101 14 [1,5,0,10,2,0,8,9,13,11,3,4] [] Required := by
  refine priced 84 [(3,p 0x4c9314418834518828c2),(6,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step263308 : Forces 13 101 13 [1,5,0,10,2,0,8,9,0,11,3,4] [] Required := by
  refine splitGap ?_ step353596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353597⟩, True.intro⟩, True.intro⟩, step353598⟩, True.intro⟩, True.intro⟩, step353599⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175232 : Forces 13 101 12 [1,5,0,10,2,0,8,9,0,11,3,4] [] Required := by
  refine advance 3 5 ?_ step263308
  decide +kernel

theorem step108654 : Forces 13 101 11 [1,5,0,10,2,0,8,9,0,0,3,4] [] Required := by
  refine splitGap ?_ step175228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175229⟩, True.intro⟩, True.intro⟩, step175230⟩, True.intro⟩, True.intro⟩, step175231⟩, step175232⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175233 : Forces 13 101 12 [1,5,0,0,2,10,8,9,0,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step175234 : Forces 13 101 12 [1,5,11,0,2,10,8,9,0,0,3,4] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step175235 : Forces 13 101 12 [1,5,0,11,2,10,8,9,0,0,3,4] [] Required := by
  refine priced 10003 [(189,p 0x65931281693894984a4a3c618830c2),(377,p 0x65931281493894984a4a3c618830c2),(189,p 0x65931281493894984a4a34518828c2),(754,p 0x6494a418c6)] ?_
  decide +kernel

theorem step175236 : Forces 13 101 12 [1,5,0,0,2,10,8,9,11,0,3,4] [] Required := by
  refine collision 4 7 7 9 20 ?_
  decide +kernel

theorem step175237 : Forces 13 101 12 [1,5,0,0,2,10,8,9,0,11,3,4] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step108655 : Forces 13 101 11 [1,5,0,0,2,10,8,9,0,0,3,4] [] Required := by
  refine splitGap ?_ step175233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175234⟩, step175235⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175236⟩, step175237⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175238 : Forces 13 101 12 [1,5,0,0,2,0,8,9,10,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step175239 : Forces 13 101 12 [1,5,11,0,2,0,8,9,10,0,3,4] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step175240 : Forces 13 101 12 [1,5,0,11,2,0,8,9,10,0,3,4] [] Required := by
  refine priced 9997 [(357,p 0xc98a48c5205a8e4c9314418834518828c2),(179,p 0xc98a48c520528e44831439882c518828c2),(535,p 0x64c5245a9044831439882c518828c2)] ?_
  decide +kernel

theorem step175241 : Forces 13 101 12 [1,5,0,0,2,11,8,9,10,0,3,4] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step175242 : Forces 13 101 12 [1,5,0,0,2,0,8,9,10,11,3,4] [] Required := by
  refine priced 33 [(2,p 0x992628f2c518828c2),(1,p 0x890628d2c518828c2),(2,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step108656 : Forces 13 101 11 [1,5,0,0,2,0,8,9,10,0,3,4] [] Required := by
  refine splitGap ?_ step175238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175239⟩, step175240⟩, True.intro⟩, step175241⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175242⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108657 : Forces 13 101 11 [1,5,0,0,2,0,8,9,0,10,3,4] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step56578 : Forces 13 101 10 [1,5,0,0,2,0,8,9,0,0,3,4] [] Required := by
  refine splitGap ?_ step108652 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108653⟩, step108654⟩, True.intro⟩, step108655⟩, True.intro⟩, True.intro⟩, step108656⟩, step108657⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108658 : Forces 13 101 11 [1,5,0,0,2,0,8,0,9,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step175243 : Forces 13 101 12 [1,5,10,0,2,0,8,0,9,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step175244 : Forces 13 101 12 [1,5,10,11,2,0,8,0,9,0,3,4] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step263309 : Forces 13 101 13 [1,5,10,0,2,11,8,0,9,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step263310 : Forces 13 101 13 [1,5,10,12,2,11,8,0,9,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step263311 : Forces 13 101 13 [1,5,10,0,2,11,8,12,9,0,3,4] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step263312 : Forces 13 101 13 [1,5,10,0,2,11,8,0,9,12,3,4] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step175245 : Forces 13 101 12 [1,5,10,0,2,11,8,0,9,0,3,4] [] Required := by
  refine splitGap ?_ step263309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step263310⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263311⟩, True.intro⟩, step263312⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263313 : Forces 13 101 13 [1,5,10,0,2,0,8,11,9,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step263314 : Forces 13 101 13 [1,5,10,12,2,0,8,11,9,0,3,4] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step263315 : Forces 13 101 13 [1,5,10,0,2,12,8,11,9,0,3,4] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step263316 : Forces 13 101 13 [1,5,10,0,2,0,8,11,9,12,3,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step175246 : Forces 13 101 12 [1,5,10,0,2,0,8,11,9,0,3,4] [] Required := by
  refine splitGap ?_ step263313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step263314⟩, True.intro⟩, step263315⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263316⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263317 : Forces 13 101 13 [1,5,10,0,2,0,8,0,9,11,3,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step263318 : Forces 13 101 13 [1,5,10,12,2,0,8,0,9,11,3,4] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step263319 : Forces 13 101 13 [1,5,10,0,2,12,8,0,9,11,3,4] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step263320 : Forces 13 101 13 [1,5,10,0,2,0,8,12,9,11,3,4] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step175247 : Forces 13 101 12 [1,5,10,0,2,0,8,0,9,11,3,4] [] Required := by
  refine splitGap ?_ step263317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step263318⟩, True.intro⟩, step263319⟩, True.intro⟩, step263320⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108659 : Forces 13 101 11 [1,5,10,0,2,0,8,0,9,0,3,4] [] Required := by
  refine splitGap ?_ step175243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175244⟩, True.intro⟩, step175245⟩, True.intro⟩, step175246⟩, True.intro⟩, step175247⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175248 : Forces 13 101 12 [1,5,0,10,2,0,8,0,9,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step175249 : Forces 13 101 12 [1,5,11,10,2,0,8,0,9,0,3,4] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step175250 : Forces 13 101 12 [1,5,0,10,2,11,8,0,9,0,3,4] [] Required := by
  refine priced 9 [(1,p 0x64c524a928388418420a2c518828c2),(2,p 0xa5284210)] ?_
  decide +kernel

theorem step175251 : Forces 13 101 12 [1,5,0,10,2,0,8,11,9,0,3,4] [] Required := by
  refine priced 9997 [(357,p 0xc98a48c5205a8e4c9314418834518828c2),(179,p 0xc98a48c520528e44831439882c518828c2),(535,p 0x64c5245a9044831439882c518828c2)] ?_
  decide +kernel

theorem step353600 : Forces 13 101 14 [1,5,0,10,2,0,8,0,9,11,3,4] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step353601 : Forces 13 101 14 [1,5,13,10,2,0,8,0,9,11,3,4] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step353602 : Forces 13 101 14 [1,5,0,10,2,13,8,0,9,11,3,4] [] Required := by
  refine collision 4 7 8 11 23 ?_
  decide +kernel

theorem step353603 : Forces 13 101 14 [1,5,0,10,2,0,8,13,9,11,3,4] [] Required := by
  refine priced 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] ?_
  decide +kernel

theorem step263321 : Forces 13 101 13 [1,5,0,10,2,0,8,0,9,11,3,4] [] Required := by
  refine splitGap ?_ step353600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step353601⟩, True.intro⟩, True.intro⟩, step353602⟩, True.intro⟩, step353603⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175252 : Forces 13 101 12 [1,5,0,10,2,0,8,0,9,11,3,4] [] Required := by
  refine advance 3 5 ?_ step263321
  decide +kernel

theorem step108660 : Forces 13 101 11 [1,5,0,10,2,0,8,0,9,0,3,4] [] Required := by
  refine splitGap ?_ step175248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175249⟩, True.intro⟩, True.intro⟩, step175250⟩, True.intro⟩, step175251⟩, True.intro⟩, step175252⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175253 : Forces 13 101 12 [1,5,0,0,2,10,8,0,9,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step353604 : Forces 13 101 14 [1,5,11,0,2,10,8,0,9,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step353605 : Forces 13 101 14 [1,5,11,13,2,10,8,0,9,0,3,4] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step406139 : Forces 13 101 15 [1,5,11,0,2,10,8,13,9,0,3,4] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step406140 : Forces 13 101 15 [1,5,11,14,2,10,8,13,9,0,3,4] [] Required := by
  refine collision 1 4 6 9 30 ?_
  decide +kernel

theorem step406141 : Forces 13 101 15 [1,5,11,0,2,10,8,13,9,14,3,4] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step353606 : Forces 13 101 14 [1,5,11,0,2,10,8,13,9,0,3,4] [] Required := by
  refine splitGap ?_ step406139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406140⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406141⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step353607 : Forces 13 101 14 [1,5,11,0,2,10,8,0,9,13,3,4] [] Required := by
  refine collision 4 7 9 12 20 ?_
  decide +kernel

theorem step263322 : Forces 13 101 13 [1,5,11,0,2,10,8,0,9,0,3,4] [] Required := by
  refine splitGap ?_ step353604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step353605⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353606⟩, True.intro⟩, step353607⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175254 : Forces 13 101 12 [1,5,11,0,2,10,8,0,9,0,3,4] [] Required := by
  refine advance 4 6 ?_ step263322
  decide +kernel

theorem step406142 : Forces 13 101 15 [1,5,0,11,2,10,8,0,9,0,3,4] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step406143 : Forces 13 101 15 [1,5,14,11,2,10,8,0,9,0,3,4] [] Required := by
  refine collision 0 3 4 7 20 ?_
  decide +kernel

theorem step406144 : Forces 13 101 15 [1,5,0,11,2,10,8,14,9,0,3,4] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step406145 : Forces 13 101 15 [1,5,0,11,2,10,8,0,9,14,3,4] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step353608 : Forces 13 101 14 [1,5,0,11,2,10,8,0,9,0,3,4] [] Required := by
  refine splitGap ?_ step406142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406143⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406144⟩, True.intro⟩, step406145⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263323 : Forces 13 101 13 [1,5,0,11,2,10,8,0,9,0,3,4] [] Required := by
  refine advance 3 5 ?_ step353608
  decide +kernel

theorem step175255 : Forces 13 101 12 [1,5,0,11,2,10,8,0,9,0,3,4] [] Required := by
  refine advance 4 6 ?_ step263323
  decide +kernel

theorem step175256 : Forces 13 101 12 [1,5,0,0,2,10,8,11,9,0,3,4] [] Required := by
  refine collision 4 7 7 9 20 ?_
  decide +kernel

theorem step175257 : Forces 13 101 12 [1,5,0,0,2,10,8,0,9,11,3,4] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step108661 : Forces 13 101 11 [1,5,0,0,2,10,8,0,9,0,3,4] [] Required := by
  refine splitGap ?_ step175253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175254⟩, step175255⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175256⟩, True.intro⟩, step175257⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175258 : Forces 13 101 12 [1,5,0,0,2,0,8,10,9,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step263324 : Forces 13 101 13 [1,5,11,0,2,0,8,10,9,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step263325 : Forces 13 101 13 [1,5,11,12,2,0,8,10,9,0,3,4] [] Required := by
  refine priced 6 [(1,p 0x3262924473143188)] ?_
  decide +kernel

theorem step353609 : Forces 13 101 14 [1,5,11,0,2,12,8,10,9,0,3,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step353610 : Forces 13 101 14 [1,5,11,13,2,12,8,10,9,0,3,4] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step353611 : Forces 13 101 14 [1,5,11,0,2,12,8,10,9,13,3,4] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step263326 : Forces 13 101 13 [1,5,11,0,2,12,8,10,9,0,3,4] [] Required := by
  refine splitGap ?_ step353609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step353610⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step353611⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263327 : Forces 13 101 13 [1,5,11,0,2,0,8,10,9,12,3,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step175259 : Forces 13 101 12 [1,5,11,0,2,0,8,10,9,0,3,4] [] Required := by
  refine splitGap ?_ step263324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step263325⟩, True.intro⟩, step263326⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263327⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263328 : Forces 13 101 13 [1,5,0,11,2,0,8,10,9,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step263329 : Forces 13 101 13 [1,5,12,11,2,0,8,10,9,0,3,4] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step263330 : Forces 13 101 13 [1,5,0,11,2,12,8,10,9,0,3,4] [] Required := by
  refine priced 13 [(1,p 0x19314918a40c51c528c3c618830c2)] ?_
  decide +kernel

theorem step263331 : Forces 13 101 13 [1,5,0,11,2,0,8,10,9,12,3,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step175260 : Forces 13 101 12 [1,5,0,11,2,0,8,10,9,0,3,4] [] Required := by
  refine splitGap ?_ step263328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step263329⟩, True.intro⟩, True.intro⟩, step263330⟩, True.intro⟩, True.intro⟩, True.intro⟩, step263331⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175261 : Forces 13 101 12 [1,5,0,0,2,11,8,10,9,0,3,4] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step175262 : Forces 13 101 12 [1,5,0,0,2,0,8,10,9,11,3,4] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step108662 : Forces 13 101 11 [1,5,0,0,2,0,8,10,9,0,3,4] [] Required := by
  refine splitGap ?_ step175258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175259⟩, step175260⟩, True.intro⟩, step175261⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175262⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175263 : Forces 13 101 12 [1,5,0,0,2,0,8,0,9,10,3,4] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step175264 : Forces 13 101 12 [1,5,11,0,2,0,8,0,9,10,3,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step175265 : Forces 13 101 12 [1,5,0,11,2,0,8,0,9,10,3,4] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step175266 : Forces 13 101 12 [1,5,0,0,2,11,8,0,9,10,3,4] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step175267 : Forces 13 101 12 [1,5,0,0,2,0,8,11,9,10,3,4] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step108663 : Forces 13 101 11 [1,5,0,0,2,0,8,0,9,10,3,4] [] Required := by
  refine splitGap ?_ step175263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175264⟩, step175265⟩, True.intro⟩, step175266⟩, True.intro⟩, step175267⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56579 : Forces 13 101 10 [1,5,0,0,2,0,8,0,9,0,3,4] [] Required := by
  refine splitGap ?_ step108658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108659⟩, step108660⟩, True.intro⟩, step108661⟩, True.intro⟩, step108662⟩, True.intro⟩, step108663⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step108664 : Forces 13 101 11 [1,5,0,0,2,0,8,0,0,9,3,4] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step108665 : Forces 13 101 11 [1,5,10,0,2,0,8,0,0,9,3,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step108666 : Forces 13 101 11 [1,5,0,10,2,0,8,0,0,9,3,4] [] Required := by
  refine collision 3 5 9 11 12 ?_
  decide +kernel

theorem step108667 : Forces 13 101 11 [1,5,0,0,2,10,8,0,0,9,3,4] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step175268 : Forces 13 101 12 [1,5,0,0,2,0,8,10,0,9,3,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step175269 : Forces 13 101 12 [1,5,11,0,2,0,8,10,0,9,3,4] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step406146 : Forces 13 101 15 [1,5,0,11,2,0,8,10,0,9,3,4] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step406147 : Forces 13 101 15 [1,5,14,11,2,0,8,10,0,9,3,4] [] Required := by
  refine priced 8 [(1,p 0x64b4a04a4e4483143988)] ?_
  decide +kernel

theorem step406148 : Forces 13 101 15 [1,5,0,11,2,14,8,10,0,9,3,4] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step406149 : Forces 13 101 15 [1,5,0,11,2,0,8,10,14,9,3,4] [] Required := by
  refine priced 10 [(1,p 0x44831439882c518828c2),(1,p 0x34631418c6)] ?_
  decide +kernel

theorem step353612 : Forces 13 101 14 [1,5,0,11,2,0,8,10,0,9,3,4] [] Required := by
  refine splitGap ?_ step406146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406147⟩, True.intro⟩, True.intro⟩, step406148⟩, True.intro⟩, True.intro⟩, step406149⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263332 : Forces 13 101 13 [1,5,0,11,2,0,8,10,0,9,3,4] [] Required := by
  refine advance 3 5 ?_ step353612
  decide +kernel

theorem step175270 : Forces 13 101 12 [1,5,0,11,2,0,8,10,0,9,3,4] [] Required := by
  refine advance 9 11 ?_ step263332
  decide +kernel

theorem step175271 : Forces 13 101 12 [1,5,0,0,2,11,8,10,0,9,3,4] [] Required := by
  refine priced 10000 [(1111,p 0xb92940b1c318818c2),(2222,p 0x12948b1c318818c2),(3334,p 0x94a42108)] ?_
  decide +kernel

theorem step175272 : Forces 13 101 12 [1,5,0,0,2,0,8,10,11,9,3,4] [] Required := by
  refine priced 9999 [(833,p 0x990628f2c518828c2),(834,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step108668 : Forces 13 101 11 [1,5,0,0,2,0,8,10,0,9,3,4] [] Required := by
  refine splitGap ?_ step175268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175269⟩, step175270⟩, True.intro⟩, step175271⟩, True.intro⟩, True.intro⟩, step175272⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175273 : Forces 13 101 12 [1,5,0,0,2,0,8,0,10,9,3,4] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step175274 : Forces 13 101 12 [1,5,11,0,2,0,8,0,10,9,3,4] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step406150 : Forces 13 101 15 [1,5,0,11,2,0,8,0,10,9,3,4] [14] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step406151 : Forces 13 101 15 [1,5,14,11,2,0,8,0,10,9,3,4] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step406152 : Forces 13 101 15 [1,5,0,11,2,14,8,0,10,9,3,4] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step406153 : Forces 13 101 15 [1,5,0,11,2,0,8,14,10,9,3,4] [] Required := by
  refine collision 6 8 8 11 22 ?_
  decide +kernel

theorem step353613 : Forces 13 101 14 [1,5,0,11,2,0,8,0,10,9,3,4] [] Required := by
  refine splitGap ?_ step406150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step406151⟩, True.intro⟩, True.intro⟩, step406152⟩, True.intro⟩, step406153⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step263333 : Forces 13 101 13 [1,5,0,11,2,0,8,0,10,9,3,4] [] Required := by
  refine advance 3 5 ?_ step353613
  decide +kernel

theorem step175275 : Forces 13 101 12 [1,5,0,11,2,0,8,0,10,9,3,4] [] Required := by
  refine advance 9 11 ?_ step263333
  decide +kernel

theorem step175276 : Forces 13 101 12 [1,5,0,0,2,11,8,0,10,9,3,4] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step175277 : Forces 13 101 12 [1,5,0,0,2,0,8,11,10,9,3,4] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step108669 : Forces 13 101 11 [1,5,0,0,2,0,8,0,10,9,3,4] [] Required := by
  refine splitGap ?_ step175273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step175274⟩, step175275⟩, True.intro⟩, step175276⟩, True.intro⟩, step175277⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56580 : Forces 13 101 10 [1,5,0,0,2,0,8,0,0,9,3,4] [] Required := by
  refine splitGap ?_ step108664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step108665⟩, step108666⟩, True.intro⟩, step108667⟩, True.intro⟩, step108668⟩, step108669⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25659 : Forces 13 101 9 [1,5,0,0,2,0,8,0,0,0,3,4] [] Required := by
  refine splitGap ?_ step56574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56575⟩, step56576⟩, True.intro⟩, step56577⟩, True.intro⟩, step56578⟩, step56579⟩, step56580⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
