import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step34543 : Forces 13 101 9 [1,0,3,0,0,5,0,0,7,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f1483162882),(1,p 0x64c5249a641cc3cd1083122082),(1,p 0x314a2688e730d14840e1882)] ?_
  decide +kernel

theorem step133245 : Forces 13 101 11 [1,8,3,0,0,5,0,0,7,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step133246 : Forces 13 101 11 [1,8,3,10,0,5,0,0,7,0,4,2] [] Required := by
  refine priced 4 [(1,p 0x3252924d11ce61a2948),(1,p 0x44739c294a)] ?_
  decide +kernel

theorem step376290 : Forces 13 101 14 [1,8,3,0,10,5,0,0,7,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step376291 : Forces 13 101 14 [1,8,3,13,10,5,0,0,7,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step417688 : Forces 13 101 15 [1,8,3,0,10,5,13,0,7,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step417689 : Forces 13 101 15 [1,8,3,14,10,5,13,0,7,0,4,2] [] Required := by
  refine priced 20 [(2,p 0x64c524a928389418420a),(1,p 0x3262924c841c420c)] ?_
  decide +kernel

theorem step446533 : Forces 13 101 17 [1,8,3,0,10,5,13,14,7,0,4,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step446534 : Forces 13 101 17 [1,8,3,16,10,5,13,14,7,0,4,2] [] Required := by
  refine collision 2 6 6 9 34 ?_
  decide +kernel

theorem step446535 : Forces 13 101 17 [1,8,3,0,10,5,13,14,7,16,4,2] [] Required := by
  refine collision 6 8 8 11 27 ?_
  decide +kernel

theorem step438324 : Forces 13 101 16 [1,8,3,0,10,5,13,14,7,0,4,2] [] Required := by
  refine splitGap ?_ step446533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446534⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446535⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417690 : Forces 13 101 15 [1,8,3,0,10,5,13,14,7,0,4,2] [] Required := by
  refine advance 4 6 ?_ step438324
  decide +kernel

theorem step417691 : Forces 13 101 15 [1,8,3,0,10,5,13,0,7,14,4,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step376292 : Forces 13 101 14 [1,8,3,0,10,5,13,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step417688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417689⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417690⟩, True.intro⟩, step417691⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417692 : Forces 13 101 15 [1,8,3,0,10,5,0,13,7,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step417693 : Forces 13 101 15 [1,8,3,14,10,5,0,13,7,0,4,2] [] Required := by
  refine priced 7 [(1,p 0x64c52452904c839839ca)] ?_
  decide +kernel

theorem step446536 : Forces 13 101 17 [1,8,3,0,10,5,14,13,7,0,4,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step446537 : Forces 13 101 17 [1,8,3,16,10,5,14,13,7,0,4,2] [] Required := by
  refine collision 2 6 6 9 34 ?_
  decide +kernel

theorem step446538 : Forces 13 101 17 [1,8,3,0,10,5,14,13,7,16,4,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step438325 : Forces 13 101 16 [1,8,3,0,10,5,14,13,7,0,4,2] [] Required := by
  refine splitGap ?_ step446536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446537⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446538⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417694 : Forces 13 101 15 [1,8,3,0,10,5,14,13,7,0,4,2] [] Required := by
  refine advance 4 6 ?_ step438325
  decide +kernel

theorem step417695 : Forces 13 101 15 [1,8,3,0,10,5,0,13,7,14,4,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step376293 : Forces 13 101 14 [1,8,3,0,10,5,0,13,7,0,4,2] [] Required := by
  refine splitGap ?_ step417692 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417693⟩, True.intro⟩, True.intro⟩, step417694⟩, True.intro⟩, True.intro⟩, step417695⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376294 : Forces 13 101 14 [1,8,3,0,10,5,0,0,7,13,4,2] [] Required := by
  refine priced 2 [(1,p 0x4cf1ce6122106)] ?_
  decide +kernel

theorem step301621 : Forces 13 101 13 [1,8,3,0,10,5,0,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step376290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step376291⟩, True.intro⟩, True.intro⟩, step376292⟩, step376293⟩, True.intro⟩, step376294⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209415 : Forces 13 101 12 [1,8,3,0,10,5,0,0,7,0,4,2] [] Required := by
  refine advance 0 3 ?_ step301621
  decide +kernel

theorem step133247 : Forces 13 101 11 [1,8,3,0,10,5,0,0,7,0,4,2] [] Required := by
  refine advance 1 3 ?_ step209415
  decide +kernel

theorem step376295 : Forces 13 101 14 [1,8,3,0,0,5,10,0,7,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step376296 : Forces 13 101 14 [1,8,3,13,0,5,10,0,7,0,4,2] [] Required := by
  refine priced 2 [(1,p 0x16a508420294a),(1,p 0x8420294a)] ?_
  decide +kernel

theorem step417696 : Forces 13 101 15 [1,8,3,0,13,5,10,0,7,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step417697 : Forces 13 101 15 [1,8,3,14,13,5,10,0,7,0,4,2] [] Required := by
  refine priced 1 [(1,p 0xa5284210)] ?_
  decide +kernel

theorem step446539 : Forces 13 101 17 [1,8,3,0,13,5,10,14,7,0,4,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step446540 : Forces 13 101 17 [1,8,3,16,13,5,10,14,7,0,4,2] [] Required := by
  refine collision 3 5 5 8 29 ?_
  decide +kernel

theorem step446541 : Forces 13 101 17 [1,8,3,0,13,5,10,14,7,16,4,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step438326 : Forces 13 101 16 [1,8,3,0,13,5,10,14,7,0,4,2] [] Required := by
  refine splitGap ?_ step446539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446540⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446541⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417698 : Forces 13 101 15 [1,8,3,0,13,5,10,14,7,0,4,2] [] Required := by
  refine advance 5 7 ?_ step438326
  decide +kernel

theorem step417699 : Forces 13 101 15 [1,8,3,0,13,5,10,0,7,14,4,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step376297 : Forces 13 101 14 [1,8,3,0,13,5,10,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step417696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417697⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417698⟩, True.intro⟩, step417699⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417700 : Forces 13 101 15 [1,8,3,0,0,5,10,13,7,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step417701 : Forces 13 101 15 [1,8,3,14,0,5,10,13,7,0,4,2] [] Required := by
  refine priced 1 [(1,p 0xa528294a)] ?_
  decide +kernel

theorem step446542 : Forces 13 101 17 [1,8,3,0,14,5,10,13,7,0,4,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step446543 : Forces 13 101 17 [1,8,3,16,14,5,10,13,7,0,4,2] [] Required := by
  refine collision 3 5 6 9 30 ?_
  decide +kernel

theorem step446544 : Forces 13 101 17 [1,8,3,0,14,5,10,13,7,16,4,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step438327 : Forces 13 101 16 [1,8,3,0,14,5,10,13,7,0,4,2] [] Required := by
  refine splitGap ?_ step446542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446543⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446544⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417702 : Forces 13 101 15 [1,8,3,0,14,5,10,13,7,0,4,2] [] Required := by
  refine advance 5 7 ?_ step438327
  decide +kernel

theorem step417703 : Forces 13 101 15 [1,8,3,0,0,5,10,13,7,14,4,2] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step376298 : Forces 13 101 14 [1,8,3,0,0,5,10,13,7,0,4,2] [] Required := by
  refine splitGap ?_ step417700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417701⟩, step417702⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417703⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376299 : Forces 13 101 14 [1,8,3,0,0,5,10,0,7,13,4,2] [] Required := by
  refine priced 8 [(1,p 0x264a0e21061e68841842082102),(1,p 0x4c841c6922106)] ?_
  decide +kernel

theorem step301622 : Forces 13 101 13 [1,8,3,0,0,5,10,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step376295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step376296⟩, step376297⟩, True.intro⟩, True.intro⟩, step376298⟩, True.intro⟩, step376299⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209416 : Forces 13 101 12 [1,8,3,0,0,5,10,0,7,0,4,2] [] Required := by
  refine advance 0 3 ?_ step301622
  decide +kernel

theorem step133248 : Forces 13 101 11 [1,8,3,0,0,5,10,0,7,0,4,2] [] Required := by
  refine advance 1 3 ?_ step209416
  decide +kernel

theorem step376300 : Forces 13 101 14 [1,8,3,0,0,5,0,10,7,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step417704 : Forces 13 101 15 [1,8,3,13,0,5,0,10,7,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step438328 : Forces 13 101 16 [1,8,3,13,14,5,0,10,7,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step438329 : Forces 13 101 16 [1,8,3,13,14,5,15,10,7,0,4,2] [] Required := by
  refine collision 3 6 6 9 32 ?_
  decide +kernel

theorem step438330 : Forces 13 101 16 [1,8,3,13,14,5,0,10,7,15,4,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step417705 : Forces 13 101 15 [1,8,3,13,14,5,0,10,7,0,4,2] [] Required := by
  refine splitGap ?_ step438328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438329⟩, True.intro⟩, True.intro⟩, step438330⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417706 : Forces 13 101 15 [1,8,3,13,0,5,14,10,7,0,4,2] [] Required := by
  refine collision 1 4 6 8 24 ?_
  decide +kernel

theorem step417707 : Forces 13 101 15 [1,8,3,13,0,5,0,10,7,14,4,2] [] Required := by
  refine collision 0 4 8 11 25 ?_
  decide +kernel

theorem step376301 : Forces 13 101 14 [1,8,3,13,0,5,0,10,7,0,4,2] [] Required := by
  refine splitGap ?_ step417704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417705⟩, True.intro⟩, step417706⟩, True.intro⟩, True.intro⟩, step417707⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417708 : Forces 13 101 15 [1,8,3,0,13,5,0,10,7,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step417709 : Forces 13 101 15 [1,8,3,14,13,5,0,10,7,0,4,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step438331 : Forces 13 101 16 [1,8,3,0,13,5,14,10,7,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step438332 : Forces 13 101 16 [1,8,3,15,13,5,14,10,7,0,4,2] [] Required := by
  refine collision 2 5 6 9 31 ?_
  decide +kernel

theorem step438333 : Forces 13 101 16 [1,8,3,0,13,5,14,10,7,15,4,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step417710 : Forces 13 101 15 [1,8,3,0,13,5,14,10,7,0,4,2] [] Required := by
  refine splitGap ?_ step438331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438332⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438333⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417711 : Forces 13 101 15 [1,8,3,0,13,5,0,10,7,14,4,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step376302 : Forces 13 101 14 [1,8,3,0,13,5,0,10,7,0,4,2] [] Required := by
  refine splitGap ?_ step417708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417709⟩, True.intro⟩, True.intro⟩, step417710⟩, True.intro⟩, True.intro⟩, step417711⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417712 : Forces 13 101 15 [1,8,3,0,0,5,13,10,7,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step417713 : Forces 13 101 15 [1,8,3,14,0,5,13,10,7,0,4,2] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step438334 : Forces 13 101 16 [1,8,3,0,14,5,13,10,7,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step438335 : Forces 13 101 16 [1,8,3,15,14,5,13,10,7,0,4,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step438336 : Forces 13 101 16 [1,8,3,0,14,5,13,10,7,15,4,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step417714 : Forces 13 101 15 [1,8,3,0,14,5,13,10,7,0,4,2] [] Required := by
  refine splitGap ?_ step438334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438335⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438336⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step417715 : Forces 13 101 15 [1,8,3,0,0,5,13,10,7,14,4,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step376303 : Forces 13 101 14 [1,8,3,0,0,5,13,10,7,0,4,2] [] Required := by
  refine splitGap ?_ step417712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417713⟩, step417714⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417715⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376304 : Forces 13 101 14 [1,8,3,0,0,5,0,10,7,13,4,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step301623 : Forces 13 101 13 [1,8,3,0,0,5,0,10,7,0,4,2] [] Required := by
  refine splitGap ?_ step376300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step376301⟩, step376302⟩, True.intro⟩, step376303⟩, True.intro⟩, True.intro⟩, step376304⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209417 : Forces 13 101 12 [1,8,3,0,0,5,0,10,7,0,4,2] [] Required := by
  refine advance 0 3 ?_ step301623
  decide +kernel

theorem step133249 : Forces 13 101 11 [1,8,3,0,0,5,0,10,7,0,4,2] [] Required := by
  refine advance 1 3 ?_ step209417
  decide +kernel

theorem step133250 : Forces 13 101 11 [1,8,3,0,0,5,0,0,7,10,4,2] [] Required := by
  refine priced 10002 [(1429,p 0x4cf1ce61a58841842082102),(2857,p 0x44f1ce61a2108)] ?_
  decide +kernel

theorem step73746 : Forces 13 101 10 [1,8,3,0,0,5,0,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step133245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step133246⟩, step133247⟩, True.intro⟩, step133248⟩, step133249⟩, True.intro⟩, step133250⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34544 : Forces 13 101 9 [1,8,3,0,0,5,0,0,7,0,4,2] [] Required := by
  refine advance 0 2 ?_ step73746
  decide +kernel

theorem step34545 : Forces 13 101 9 [1,0,3,8,0,5,0,0,7,0,4,2] [] Required := by
  refine priced 10000 [(577,p 0x32629255324e61e314818a3122082),(192,p 0x32629255320e61e314818a3122082),(193,p 0x3262924d320e61e314818a3122082),(384,p 0x3262924d320e61e314814a3122082),(192,p 0x3262924d320e61a314814a3122082),(193,p 0x4cf1ce60e1882)] ?_
  decide +kernel

theorem step73747 : Forces 13 101 10 [1,0,3,0,8,5,0,0,7,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step73748 : Forces 13 101 10 [1,9,3,0,8,5,0,0,7,0,4,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step73749 : Forces 13 101 10 [1,0,3,9,8,5,0,0,7,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step133251 : Forces 13 101 11 [1,0,3,0,8,5,9,0,7,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step133252 : Forces 13 101 11 [1,10,3,0,8,5,9,0,7,0,4,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step133253 : Forces 13 101 11 [1,0,3,10,8,5,9,0,7,0,4,2] [] Required := by
  refine collision 2 4 4 6 13 ?_
  decide +kernel

theorem step209418 : Forces 13 101 12 [1,0,3,0,8,5,9,10,7,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step209419 : Forces 13 101 12 [1,11,3,0,8,5,9,10,7,0,4,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step209420 : Forces 13 101 12 [1,0,3,11,8,5,9,10,7,0,4,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step209421 : Forces 13 101 12 [1,0,3,0,8,5,9,10,7,11,4,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step133254 : Forces 13 101 11 [1,0,3,0,8,5,9,10,7,0,4,2] [] Required := by
  refine splitGap ?_ step209418 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step209419⟩, True.intro⟩, step209420⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step209421⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133255 : Forces 13 101 11 [1,0,3,0,8,5,9,0,7,10,4,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step73750 : Forces 13 101 10 [1,0,3,0,8,5,9,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step133251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133252⟩, True.intro⟩, step133253⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133254⟩, True.intro⟩, step133255⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133256 : Forces 13 101 11 [1,0,3,0,8,5,0,9,7,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step133257 : Forces 13 101 11 [1,10,3,0,8,5,0,9,7,0,4,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step133258 : Forces 13 101 11 [1,0,3,10,8,5,0,9,7,0,4,2] [] Required := by
  refine collision 2 4 4 6 13 ?_
  decide +kernel

theorem step209422 : Forces 13 101 12 [1,0,3,0,8,5,10,9,7,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step209423 : Forces 13 101 12 [1,11,3,0,8,5,10,9,7,0,4,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step209424 : Forces 13 101 12 [1,0,3,11,8,5,10,9,7,0,4,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step209425 : Forces 13 101 12 [1,0,3,0,8,5,10,9,7,11,4,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step133259 : Forces 13 101 11 [1,0,3,0,8,5,10,9,7,0,4,2] [] Required := by
  refine splitGap ?_ step209422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step209423⟩, True.intro⟩, step209424⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step209425⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133260 : Forces 13 101 11 [1,0,3,0,8,5,0,9,7,10,4,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step73751 : Forces 13 101 10 [1,0,3,0,8,5,0,9,7,0,4,2] [] Required := by
  refine splitGap ?_ step133256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133257⟩, True.intro⟩, step133258⟩, True.intro⟩, True.intro⟩, step133259⟩, True.intro⟩, True.intro⟩, step133260⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73752 : Forces 13 101 10 [1,0,3,0,8,5,0,0,7,9,4,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step34546 : Forces 13 101 9 [1,0,3,0,8,5,0,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step73747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73748⟩, True.intro⟩, step73749⟩, True.intro⟩, True.intro⟩, step73750⟩, step73751⟩, True.intro⟩, step73752⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73753 : Forces 13 101 10 [1,0,3,0,0,5,8,0,7,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step73754 : Forces 13 101 10 [1,9,3,0,0,5,8,0,7,0,4,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step73755 : Forces 13 101 10 [1,0,3,9,0,5,8,0,7,0,4,2] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e25061e314818a3122082)] ?_
  decide +kernel

theorem step133261 : Forces 13 101 11 [1,0,3,0,9,5,8,0,7,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step133262 : Forces 13 101 11 [1,10,3,0,9,5,8,0,7,0,4,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step133263 : Forces 13 101 11 [1,0,3,10,9,5,8,0,7,0,4,2] [] Required := by
  refine collision 2 4 5 7 13 ?_
  decide +kernel

theorem step209426 : Forces 13 101 12 [1,0,3,0,9,5,8,10,7,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step209427 : Forces 13 101 12 [1,11,3,0,9,5,8,10,7,0,4,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step209428 : Forces 13 101 12 [1,0,3,11,9,5,8,10,7,0,4,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step209429 : Forces 13 101 12 [1,0,3,0,9,5,8,10,7,11,4,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step133264 : Forces 13 101 11 [1,0,3,0,9,5,8,10,7,0,4,2] [] Required := by
  refine splitGap ?_ step209426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step209427⟩, True.intro⟩, step209428⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step209429⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133265 : Forces 13 101 11 [1,0,3,0,9,5,8,0,7,10,4,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step73756 : Forces 13 101 10 [1,0,3,0,9,5,8,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step133261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133262⟩, True.intro⟩, step133263⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133264⟩, True.intro⟩, step133265⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133266 : Forces 13 101 11 [1,0,3,0,0,5,8,9,7,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x64c524629044f1483162882),(1,p 0x3262923cd1083122082),(1,p 0x18a50d14840e1882)] ?_
  decide +kernel

theorem step133267 : Forces 13 101 11 [1,10,3,0,0,5,8,9,7,0,4,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step133268 : Forces 13 101 11 [1,0,3,10,0,5,8,9,7,0,4,2] [] Required := by
  refine collision 2 4 5 7 13 ?_
  decide +kernel

theorem step209430 : Forces 13 101 12 [1,0,3,0,10,5,8,9,7,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a40f1483162882),(1,p 0xc98a48d1083122082),(1,p 0x629414840e1882)] ?_
  decide +kernel

theorem step209431 : Forces 13 101 12 [1,11,3,0,10,5,8,9,7,0,4,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step209432 : Forces 13 101 12 [1,0,3,11,10,5,8,9,7,0,4,2] [] Required := by
  refine collision 2 5 6 9 24 ?_
  decide +kernel

theorem step209433 : Forces 13 101 12 [1,0,3,0,10,5,8,9,7,11,4,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step133269 : Forces 13 101 11 [1,0,3,0,10,5,8,9,7,0,4,2] [] Required := by
  refine splitGap ?_ step209430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step209431⟩, True.intro⟩, step209432⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step209433⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133270 : Forces 13 101 11 [1,0,3,0,0,5,8,9,7,10,4,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step73757 : Forces 13 101 10 [1,0,3,0,0,5,8,9,7,0,4,2] [] Required := by
  refine splitGap ?_ step133266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133267⟩, True.intro⟩, step133268⟩, step133269⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133270⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73758 : Forces 13 101 10 [1,0,3,0,0,5,8,0,7,9,4,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step34547 : Forces 13 101 9 [1,0,3,0,0,5,8,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step73753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73754⟩, True.intro⟩, step73755⟩, step73756⟩, True.intro⟩, True.intro⟩, step73757⟩, True.intro⟩, step73758⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73759 : Forces 13 101 10 [1,0,3,0,0,5,0,8,7,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f1483162882),(1,p 0x1931492641cc3cd1083122082),(1,p 0xc52888e730d14840e1882)] ?_
  decide +kernel

theorem step209434 : Forces 13 101 12 [1,9,3,0,0,5,0,8,7,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step209435 : Forces 13 101 12 [1,9,3,11,0,5,0,8,7,0,4,2] [] Required := by
  refine priced 9 [(1,p 0x32629231482649cc3c62903146),(2,p 0x739c294a)] ?_
  decide +kernel

theorem step417716 : Forces 13 101 15 [1,9,3,0,11,5,0,8,7,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step417717 : Forces 13 101 15 [1,9,3,14,11,5,0,8,7,0,4,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step449857 : Forces 13 101 18 [1,9,3,0,11,5,14,8,7,0,4,2] [17] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step449858 : Forces 13 101 18 [1,9,3,17,11,5,14,8,7,0,4,2] [] Required := by
  refine collision 1 4 6 9 29 ?_
  decide +kernel

theorem step449859 : Forces 13 101 18 [1,9,3,0,11,5,14,8,7,17,4,2] [] Required := by
  refine collision 4 7 8 12 30 ?_
  decide +kernel

theorem step446545 : Forces 13 101 17 [1,9,3,0,11,5,14,8,7,0,4,2] [] Required := by
  refine splitGap ?_ step449857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step449858⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449859⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step438337 : Forces 13 101 16 [1,9,3,0,11,5,14,8,7,0,4,2] [] Required := by
  refine advance 4 6 ?_ step446545
  decide +kernel

theorem step417718 : Forces 13 101 15 [1,9,3,0,11,5,14,8,7,0,4,2] [] Required := by
  refine advance 7 9 ?_ step438337
  decide +kernel

theorem step417719 : Forces 13 101 15 [1,9,3,0,11,5,0,8,7,14,4,2] [] Required := by
  refine priced 2 [(1,p 0xf1ce6122106)] ?_
  decide +kernel

theorem step376305 : Forces 13 101 14 [1,9,3,0,11,5,0,8,7,0,4,2] [] Required := by
  refine splitGap ?_ step417716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417717⟩, True.intro⟩, True.intro⟩, step417718⟩, True.intro⟩, True.intro⟩, step417719⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301624 : Forces 13 101 13 [1,9,3,0,11,5,0,8,7,0,4,2] [] Required := by
  refine advance 0 3 ?_ step376305
  decide +kernel

theorem step209436 : Forces 13 101 12 [1,9,3,0,11,5,0,8,7,0,4,2] [] Required := by
  refine advance 1 3 ?_ step301624
  decide +kernel

theorem step417720 : Forces 13 101 15 [1,9,3,0,0,5,11,8,7,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step417721 : Forces 13 101 15 [1,9,3,14,0,5,11,8,7,0,4,2] [] Required := by
  refine collision 1 4 6 9 26 ?_
  decide +kernel

theorem step417722 : Forces 13 101 15 [1,9,3,0,14,5,11,8,7,0,4,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step417723 : Forces 13 101 15 [1,9,3,0,0,5,11,8,7,14,4,2] [] Required := by
  refine priced 10001 [(833,p 0x1e68a41842082102),(834,p 0x1e58841842082102)] ?_
  decide +kernel

theorem step376306 : Forces 13 101 14 [1,9,3,0,0,5,11,8,7,0,4,2] [] Required := by
  refine splitGap ?_ step417720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step417721⟩, step417722⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417723⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step301625 : Forces 13 101 13 [1,9,3,0,0,5,11,8,7,0,4,2] [] Required := by
  refine advance 0 3 ?_ step376306
  decide +kernel

theorem step209437 : Forces 13 101 12 [1,9,3,0,0,5,11,8,7,0,4,2] [] Required := by
  refine advance 1 3 ?_ step301625
  decide +kernel

theorem step209438 : Forces 13 101 12 [1,9,3,0,0,5,0,8,7,11,4,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step133271 : Forces 13 101 11 [1,9,3,0,0,5,0,8,7,0,4,2] [] Required := by
  refine splitGap ?_ step209434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step209435⟩, step209436⟩, True.intro⟩, step209437⟩, True.intro⟩, True.intro⟩, step209438⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73760 : Forces 13 101 10 [1,9,3,0,0,5,0,8,7,0,4,2] [] Required := by
  refine advance 0 2 ?_ step133271
  decide +kernel

theorem step73761 : Forces 13 101 10 [1,0,3,9,0,5,0,8,7,0,4,2] [] Required := by
  refine priced 7 [(1,p 0x19314914a41324e61e314818a3122082)] ?_
  decide +kernel

theorem step133272 : Forces 13 101 11 [1,0,3,0,9,5,0,8,7,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f1483162882),(1,p 0xc98a49320e60e728d1083122082),(1,p 0x314a2239cc14840e1882)] ?_
  decide +kernel

theorem step133273 : Forces 13 101 11 [1,10,3,0,9,5,0,8,7,0,4,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step133274 : Forces 13 101 11 [1,0,3,10,9,5,0,8,7,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x64c52462904c939841ca1ce4162882),(1,p 0x1931492641cc1ce5122082),(1,p 0x18a5111ce60e1882)] ?_
  decide +kernel

theorem step133275 : Forces 13 101 11 [1,0,3,0,9,5,10,8,7,0,4,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step133276 : Forces 13 101 11 [1,0,3,0,9,5,0,8,7,10,4,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step73762 : Forces 13 101 10 [1,0,3,0,9,5,0,8,7,0,4,2] [] Required := by
  refine splitGap ?_ step133272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133273⟩, True.intro⟩, step133274⟩, True.intro⟩, True.intro⟩, step133275⟩, True.intro⟩, True.intro⟩, step133276⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133277 : Forces 13 101 11 [1,0,3,0,0,5,9,8,7,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x64c524629044f1483162882),(1,p 0x3262923cd1083122082),(1,p 0x18a50d14840e1882)] ?_
  decide +kernel

theorem step133278 : Forces 13 101 11 [1,10,3,0,0,5,9,8,7,0,4,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step133279 : Forces 13 101 11 [1,0,3,10,0,5,9,8,7,0,4,2] [] Required := by
  refine priced 10002 [(1176,p 0x32629229481e314818a3122082),(295,p 0xc98a48f18a4122082),(294,p 0x14a50e1882)] ?_
  decide +kernel

theorem step133280 : Forces 13 101 11 [1,0,3,0,10,5,9,8,7,0,4,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step133281 : Forces 13 101 11 [1,0,3,0,0,5,9,8,7,10,4,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step73763 : Forces 13 101 10 [1,0,3,0,0,5,9,8,7,0,4,2] [] Required := by
  refine splitGap ?_ step133277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133278⟩, True.intro⟩, step133279⟩, step133280⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step133281⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73764 : Forces 13 101 10 [1,0,3,0,0,5,0,8,7,9,4,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step34548 : Forces 13 101 9 [1,0,3,0,0,5,0,8,7,0,4,2] [] Required := by
  refine splitGap ?_ step73759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73760⟩, True.intro⟩, step73761⟩, step73762⟩, True.intro⟩, step73763⟩, True.intro⟩, True.intro⟩, step73764⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34549 : Forces 13 101 9 [1,0,3,0,0,5,0,0,7,8,4,2] [] Required := by
  refine priced 9998 [(357,p 0xca649cc3cd1883122082),(714,p 0xaa641cc3cd18830e1882),(1250,p 0x99e39cc34910830e1882)] ?_
  decide +kernel

theorem step15434 : Forces 13 101 8 [1,0,3,0,0,5,0,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step34543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34544⟩, True.intro⟩, step34545⟩, step34546⟩, True.intro⟩, step34547⟩, step34548⟩, True.intro⟩, step34549⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34550 : Forces 13 101 9 [1,0,3,0,0,5,0,0,0,7,4,2] [8] Required := by
  refine priced 18 [(1,p 0x32ca649cc44f1483162882),(1,p 0x329a641cc3cd1083122082),(1,p 0x9a688e730d14840e1882)] ?_
  decide +kernel

theorem step34551 : Forces 13 101 9 [1,8,3,0,0,5,0,0,0,7,4,2] [] Required := by
  refine collision 1 3 9 11 11 ?_
  decide +kernel

theorem step34552 : Forces 13 101 9 [1,0,3,8,0,5,0,0,0,7,4,2] [] Required := by
  refine collision 2 4 9 11 11 ?_
  decide +kernel

theorem step34553 : Forces 13 101 9 [1,0,3,0,8,5,0,0,0,7,4,2] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step34554 : Forces 13 101 9 [1,0,3,0,0,5,8,0,0,7,4,2] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step73765 : Forces 13 101 10 [1,0,3,0,0,5,0,8,0,7,4,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f1483162882),(1,p 0x1925282641cc3cd1083122082),(1,p 0x4c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step73766 : Forces 13 101 10 [1,9,3,0,0,5,0,8,0,7,4,2] [] Required := by
  refine collision 0 3 9 12 13 ?_
  decide +kernel

theorem step73767 : Forces 13 101 10 [1,0,3,9,0,5,0,8,0,7,4,2] [] Required := by
  refine priced 5001 [(682,p 0xc94941320e61e314818a3122082),(227,p 0x25292239cc14a50e1882)] ?_
  decide +kernel

theorem step133282 : Forces 13 101 11 [1,0,3,0,9,5,0,8,0,7,4,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step133283 : Forces 13 101 11 [1,10,3,0,9,5,0,8,0,7,4,2] [] Required := by
  refine collision 1 3 9 12 13 ?_
  decide +kernel

theorem step133284 : Forces 13 101 11 [1,0,3,10,9,5,0,8,0,7,4,2] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step133285 : Forces 13 101 11 [1,0,3,0,9,5,10,8,0,7,4,2] [] Required := by
  refine priced 9998 [(263,p 0x64c4a0624e312612929120831a3082),(263,p 0xa92940b14830e1882),(1579,p 0xa92940b10830e1882)] ?_
  decide +kernel

theorem step133286 : Forces 13 101 11 [1,0,3,0,9,5,0,8,10,7,4,2] [] Required := by
  refine priced 10000 [(366,p 0x1324e610728d1883122082),(975,p 0x111ce60e728d14830e1882),(732,p 0x111ce60e728b10830e1882),(244,p 0x1ce70e1882)] ?_
  decide +kernel

theorem step73768 : Forces 13 101 10 [1,0,3,0,9,5,0,8,0,7,4,2] [] Required := by
  refine splitGap ?_ step133282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step133283⟩, True.intro⟩, step133284⟩, True.intro⟩, True.intro⟩, step133285⟩, True.intro⟩, step133286⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73769 : Forces 13 101 10 [1,0,3,0,0,5,9,8,0,7,4,2] [] Required := by
  refine priced 10000 [(588,p 0xc98940949c4a4c44f1883122082),(294,p 0xc98940949c4a4c44d1883122082),(1177,p 0x4a5234910830e1882)] ?_
  decide +kernel

theorem step73770 : Forces 13 101 10 [1,0,3,0,0,5,0,8,9,7,4,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f1483162882),(1,p 0x2641cc3cd1083122082),(1,p 0x88e730d14840e1882)] ?_
  decide +kernel

theorem step34555 : Forces 13 101 9 [1,0,3,0,0,5,0,8,0,7,4,2] [] Required := by
  refine splitGap ?_ step73765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73766⟩, True.intro⟩, step73767⟩, step73768⟩, True.intro⟩, step73769⟩, True.intro⟩, step73770⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34556 : Forces 13 101 9 [1,0,3,0,0,5,0,0,8,7,4,2] [] Required := by
  refine priced 9998 [(357,p 0xca649cc3cd1883122082),(714,p 0xaa641cc3cd18830e1882),(1250,p 0x99e39cc34910830e1882)] ?_
  decide +kernel

theorem step15435 : Forces 13 101 8 [1,0,3,0,0,5,0,0,0,7,4,2] [] Required := by
  refine splitGap ?_ step34550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34551⟩, True.intro⟩, step34552⟩, step34553⟩, True.intro⟩, step34554⟩, step34555⟩, step34556⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15436 : Forces 13 101 8 [1,0,3,0,0,0,5,0,0,0,4,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2c92839344f1483162882),(1,p 0xcb299283913cd1083122082),(1,p 0x329a6420e3cd14840e1882)] ?_
  decide +kernel

theorem step15437 : Forces 13 101 8 [1,7,3,0,0,0,5,0,0,0,4,2] [] Required := by
  refine priced 1 [(1,p 0x154c84206962108)] ?_
  decide +kernel

theorem step34557 : Forces 13 101 9 [1,0,3,7,0,0,5,0,0,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c9a2394814a3162882),(1,p 0x32ca64a0e44f18a4122082),(1,p 0x329a6420e3cd14a40e1882)] ?_
  decide +kernel

theorem step34558 : Forces 13 101 9 [1,8,3,7,0,0,5,0,0,0,4,2] [] Required := by
  refine priced 10 [(1,p 0xcb299283913c52902946),(1,p 0xcaa99283913c52902946)] ?_
  decide +kernel

theorem step34559 : Forces 13 101 9 [1,0,3,7,8,0,5,0,0,0,4,2] [] Required := by
  refine priced 100 [(3,p 0x32cb2620e4c8314418820c31a3082),(1,p 0x32cb2620e44831439881cc3162882),(4,p 0x19655250722398a18c4162882),(2,p 0x19653250722398a18c4122082),(3,p 0xcaa990838f18c5122082)] ?_
  decide +kernel

theorem step73771 : Forces 13 101 10 [1,0,3,7,0,8,5,0,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250622394814a3162882),(1,p 0x19653250710830f18a4122082),(1,p 0xca6990838d14a40e1882)] ?_
  decide +kernel

theorem step73772 : Forces 13 101 10 [1,9,3,7,0,8,5,0,0,0,4,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step73773 : Forces 13 101 10 [1,0,3,7,9,8,5,0,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c2105162882),(1,p 0x32ca64a0e2106122082),(1,p 0x194d321070e1882)] ?_
  decide +kernel

theorem step209439 : Forces 13 101 12 [1,0,3,7,0,8,5,9,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e252622394814a3162882),(1,p 0x659252812938f18a4122082),(1,p 0x32992940d14a40e1882)] ?_
  decide +kernel

theorem step209440 : Forces 13 101 12 [1,11,3,7,0,8,5,9,0,0,4,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step209441 : Forces 13 101 12 [1,0,3,7,11,8,5,9,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e2526162882),(1,p 0xcb24a502527122082),(1,p 0x65325280e1882)] ?_
  decide +kernel

theorem step209442 : Forces 13 101 12 [1,0,3,7,0,8,5,9,11,0,4,2] [] Required := by
  refine priced 6 [(1,p 0x1931491e314814a3122082)] ?_
  decide +kernel

theorem step209443 : Forces 13 101 12 [1,0,3,7,0,8,5,9,0,11,4,2] [] Required := by
  refine priced 10003 [(211,p 0x64c4a0624e292622414820a31a3082),(423,p 0x64c4a0624e29262241481ca3162882),(1127,p 0x4a5214a50e1882)] ?_
  decide +kernel

theorem step133287 : Forces 13 101 11 [1,0,3,7,0,8,5,9,0,0,4,2] [] Required := by
  refine splitGap ?_ step209439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step209440⟩, True.intro⟩, True.intro⟩, step209441⟩, True.intro⟩, True.intro⟩, True.intro⟩, step209442⟩, step209443⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step73774 : Forces 13 101 10 [1,0,3,7,0,8,5,9,0,0,4,2] [] Required := by
  refine advance 2 4 ?_ step133287
  decide +kernel

theorem step73775 : Forces 13 101 10 [1,0,3,7,0,8,5,0,9,0,4,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e314814a3122082)] ?_
  decide +kernel

theorem step73776 : Forces 13 101 10 [1,0,3,7,0,8,5,0,0,9,4,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step34560 : Forces 13 101 9 [1,0,3,7,0,8,5,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step73771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step73772⟩, True.intro⟩, True.intro⟩, step73773⟩, True.intro⟩, True.intro⟩, step73774⟩, step73775⟩, step73776⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34561 : Forces 13 101 9 [1,0,3,7,0,0,5,8,0,0,4,2] [] Required := by
  refine priced 10000 [(488,p 0x32c98940c49c9a241481ca3162882),(853,p 0x32a92940949c89a294814a3122082),(244,p 0xc92948f14a50e1882)] ?_
  decide +kernel

theorem step34562 : Forces 13 101 9 [1,0,3,7,0,0,5,0,8,0,4,2] [] Required := by
  refine priced 10002 [(312,p 0x32629264a41c9a239481ca3162882),(313,p 0x3262924c941c99e314814a3122082),(625,p 0x3262924c941c89e294814a3122082),(313,p 0x3252924c941c89a294814a3122082)] ?_
  decide +kernel

theorem step34563 : Forces 13 101 9 [1,0,3,7,0,0,5,0,0,8,4,2] [] Required := by
  refine priced 10000 [(256,p 0x1964c41c9a241481ca3162882),(257,p 0x1954941c89e314818a3122082),(384,p 0x1954941c89e314814a3122082),(257,p 0x194c941c89e314814a3122082),(384,p 0x9a2420e3cb14a40e1882),(257,p 0x26890838f14a50e1882)] ?_
  decide +kernel

theorem step15438 : Forces 13 101 8 [1,0,3,7,0,0,5,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step34557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34558⟩, True.intro⟩, True.intro⟩, step34559⟩, step34560⟩, True.intro⟩, step34561⟩, step34562⟩, step34563⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
