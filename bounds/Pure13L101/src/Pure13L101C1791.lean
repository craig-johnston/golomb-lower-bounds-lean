import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step44703 : Forces 13 101 9 [2,1,0,0,0,5,0,0,7,0,6,4] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f2c518828c2),(1,p 0x64c5249a641cc3cd24418820c2),(1,p 0xc5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step44704 : Forces 13 101 9 [2,1,8,0,0,5,0,0,7,0,6,4] [] Required := by
  refine priced 10001 [(1667,p 0x3252924d11ce61a48841842082102),(1666,p 0x52944cf1ce61a2108),(1667,p 0x14a5111ce71a2108)] ?_
  decide +kernel

theorem step92147 : Forces 13 101 10 [2,1,0,8,0,5,0,0,7,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step92148 : Forces 13 101 10 [2,1,9,8,0,5,0,0,7,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step237288 : Forces 13 101 12 [2,1,0,8,9,5,0,0,7,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step237289 : Forces 13 101 12 [2,1,11,8,9,5,0,0,7,0,6,4] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step332722 : Forces 13 101 13 [2,1,0,8,9,5,11,0,7,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step332723 : Forces 13 101 13 [2,1,12,8,9,5,11,0,7,0,6,4] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step332724 : Forces 13 101 13 [2,1,0,8,9,5,11,12,7,0,6,4] [] Required := by
  refine priced 9997 [(278,p 0x19314918a40c51c5a8c34618830c2),(555,p 0xc98a48c5205a8e34618830c2)] ?_
  decide +kernel

theorem step332725 : Forces 13 101 13 [2,1,0,8,9,5,11,0,7,12,6,4] [] Required := by
  refine collision 3 6 9 12 22 ?_
  decide +kernel

theorem step237290 : Forces 13 101 12 [2,1,0,8,9,5,11,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step332722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332723⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332724⟩, True.intro⟩, step332725⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237291 : Forces 13 101 12 [2,1,0,8,9,5,0,11,7,0,6,4] [] Required := by
  refine priced 9997 [(278,p 0xc98a48c520b94730939441c834618830c2),(555,p 0xc98a48c520a92730939439c834618830c2)] ?_
  decide +kernel

theorem step237292 : Forces 13 101 12 [2,1,0,8,9,5,0,0,7,11,6,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step155415 : Forces 13 101 11 [2,1,0,8,9,5,0,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step237288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237289⟩, True.intro⟩, True.intro⟩, True.intro⟩, step237290⟩, step237291⟩, True.intro⟩, step237292⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92149 : Forces 13 101 10 [2,1,0,8,9,5,0,0,7,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155415
  decide +kernel

theorem step237293 : Forces 13 101 12 [2,1,0,8,0,5,9,0,7,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step237294 : Forces 13 101 12 [2,1,11,8,0,5,9,0,7,0,6,4] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step332726 : Forces 13 101 13 [2,1,0,8,11,5,9,0,7,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step332727 : Forces 13 101 13 [2,1,12,8,11,5,9,0,7,0,6,4] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step332728 : Forces 13 101 13 [2,1,0,8,11,5,9,12,7,0,6,4] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step332729 : Forces 13 101 13 [2,1,0,8,11,5,9,0,7,12,6,4] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step237295 : Forces 13 101 12 [2,1,0,8,11,5,9,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step332726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332727⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332728⟩, True.intro⟩, step332729⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step332730 : Forces 13 101 13 [2,1,0,8,0,5,9,11,7,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step332731 : Forces 13 101 13 [2,1,12,8,0,5,9,11,7,0,6,4] [] Required := by
  refine collision 2 4 6 8 20 ?_
  decide +kernel

theorem step332732 : Forces 13 101 13 [2,1,0,8,12,5,9,11,7,0,6,4] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step332733 : Forces 13 101 13 [2,1,0,8,0,5,9,11,7,12,6,4] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step237296 : Forces 13 101 12 [2,1,0,8,0,5,9,11,7,0,6,4] [] Required := by
  refine splitGap ?_ step332730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332731⟩, True.intro⟩, step332732⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332733⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237297 : Forces 13 101 12 [2,1,0,8,0,5,9,0,7,11,6,4] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step155416 : Forces 13 101 11 [2,1,0,8,0,5,9,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step237293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237294⟩, True.intro⟩, step237295⟩, True.intro⟩, True.intro⟩, step237296⟩, True.intro⟩, step237297⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92150 : Forces 13 101 10 [2,1,0,8,0,5,9,0,7,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155416
  decide +kernel

theorem step237298 : Forces 13 101 12 [2,1,0,8,0,5,0,9,7,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step237299 : Forces 13 101 12 [2,1,11,8,0,5,0,9,7,0,6,4] [] Required := by
  refine priced 10004 [(455,p 0xc98a48c520a9273111ca40c51862883142),(1363,p 0xc94a49120e61a2948)] ?_
  decide +kernel

theorem step237300 : Forces 13 101 12 [2,1,0,8,11,5,0,9,7,0,6,4] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step237301 : Forces 13 101 12 [2,1,0,8,0,5,11,9,7,0,6,4] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step237302 : Forces 13 101 12 [2,1,0,8,0,5,0,9,7,11,6,4] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step155417 : Forces 13 101 11 [2,1,0,8,0,5,0,9,7,0,6,4] [] Required := by
  refine splitGap ?_ step237298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237299⟩, True.intro⟩, step237300⟩, True.intro⟩, step237301⟩, True.intro⟩, True.intro⟩, step237302⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92151 : Forces 13 101 10 [2,1,0,8,0,5,0,9,7,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155417
  decide +kernel

theorem step92152 : Forces 13 101 10 [2,1,0,8,0,5,0,0,7,9,6,4] [] Required := by
  refine priced 10002 [(1667,p 0x55320e61e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step44705 : Forces 13 101 9 [2,1,0,8,0,5,0,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step92147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92148⟩, True.intro⟩, step92149⟩, True.intro⟩, step92150⟩, step92151⟩, True.intro⟩, step92152⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92153 : Forces 13 101 10 [2,1,0,0,8,5,0,0,7,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step92154 : Forces 13 101 10 [2,1,9,0,8,5,0,0,7,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step237303 : Forces 13 101 12 [2,1,0,9,8,5,0,0,7,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step237304 : Forces 13 101 12 [2,1,11,9,8,5,0,0,7,0,6,4] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step332734 : Forces 13 101 13 [2,1,0,9,8,5,11,0,7,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step332735 : Forces 13 101 13 [2,1,12,9,8,5,11,0,7,0,6,4] [] Required := by
  refine collision 0 4 4 7 24 ?_
  decide +kernel

theorem step332736 : Forces 13 101 13 [2,1,0,9,8,5,11,12,7,0,6,4] [] Required := by
  refine priced 9997 [(278,p 0x19314918a40c51c5a8c34618830c2),(555,p 0xc98a48c5205a8e34618830c2)] ?_
  decide +kernel

theorem step332737 : Forces 13 101 13 [2,1,0,9,8,5,11,0,7,12,6,4] [] Required := by
  refine collision 3 6 9 12 22 ?_
  decide +kernel

theorem step237305 : Forces 13 101 12 [2,1,0,9,8,5,11,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step332734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332735⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332736⟩, True.intro⟩, step332737⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237306 : Forces 13 101 12 [2,1,0,9,8,5,0,11,7,0,6,4] [] Required := by
  refine priced 9997 [(278,p 0xc98a48c520b94730939441c834618830c2),(555,p 0xc98a48c520a92730939439c834618830c2)] ?_
  decide +kernel

theorem step237307 : Forces 13 101 12 [2,1,0,9,8,5,0,0,7,11,6,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step155418 : Forces 13 101 11 [2,1,0,9,8,5,0,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step237303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237304⟩, True.intro⟩, True.intro⟩, True.intro⟩, step237305⟩, step237306⟩, True.intro⟩, step237307⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92155 : Forces 13 101 10 [2,1,0,9,8,5,0,0,7,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155418
  decide +kernel

theorem step237308 : Forces 13 101 12 [2,1,0,0,8,5,9,0,7,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step237309 : Forces 13 101 12 [2,1,11,0,8,5,9,0,7,0,6,4] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step332738 : Forces 13 101 13 [2,1,0,11,8,5,9,0,7,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step332739 : Forces 13 101 13 [2,1,12,11,8,5,9,0,7,0,6,4] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step332740 : Forces 13 101 13 [2,1,0,11,8,5,9,12,7,0,6,4] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step332741 : Forces 13 101 13 [2,1,0,11,8,5,9,0,7,12,6,4] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step237310 : Forces 13 101 12 [2,1,0,11,8,5,9,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step332738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332739⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332740⟩, True.intro⟩, step332741⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step332742 : Forces 13 101 13 [2,1,0,0,8,5,9,11,7,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step332743 : Forces 13 101 13 [2,1,12,0,8,5,9,11,7,0,6,4] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step332744 : Forces 13 101 13 [2,1,0,12,8,5,9,11,7,0,6,4] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step332745 : Forces 13 101 13 [2,1,0,0,8,5,9,11,7,12,6,4] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step237311 : Forces 13 101 12 [2,1,0,0,8,5,9,11,7,0,6,4] [] Required := by
  refine splitGap ?_ step332742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332743⟩, step332744⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332745⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237312 : Forces 13 101 12 [2,1,0,0,8,5,9,0,7,11,6,4] [] Required := by
  refine priced 3 [(1,p 0x990838d1c318818c2)] ?_
  decide +kernel

theorem step155419 : Forces 13 101 11 [2,1,0,0,8,5,9,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step237308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237309⟩, step237310⟩, True.intro⟩, True.intro⟩, True.intro⟩, step237311⟩, True.intro⟩, step237312⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92156 : Forces 13 101 10 [2,1,0,0,8,5,9,0,7,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155419
  decide +kernel

theorem step237313 : Forces 13 101 12 [2,1,0,0,8,5,0,9,7,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step237314 : Forces 13 101 12 [2,1,11,0,8,5,0,9,7,0,6,4] [] Required := by
  refine priced 10005 [(556,p 0xc98a48c520a92730939478c41862083102),(1111,p 0x16a50839c2108),(555,p 0x16a50739c2108),(1111,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step237315 : Forces 13 101 12 [2,1,0,11,8,5,0,9,7,0,6,4] [] Required := by
  refine priced 9997 [(278,p 0xc98a48c520b94730939441c834618830c2),(555,p 0xc98a48c520a92730939439c834618830c2)] ?_
  decide +kernel

theorem step237316 : Forces 13 101 12 [2,1,0,0,8,5,11,9,7,0,6,4] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step332746 : Forces 13 101 13 [2,1,0,0,8,5,0,9,7,11,6,4] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step332747 : Forces 13 101 13 [2,1,12,0,8,5,0,9,7,11,6,4] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step429005 : Forces 13 101 15 [2,1,0,12,8,5,0,9,7,11,6,4] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step429006 : Forces 13 101 15 [2,1,14,12,8,5,0,9,7,11,6,4] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step429007 : Forces 13 101 15 [2,1,0,12,8,5,14,9,7,11,6,4] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step395820 : Forces 13 101 14 [2,1,0,12,8,5,0,9,7,11,6,4] [] Required := by
  refine splitGap ?_ step429005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429006⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429007⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step332748 : Forces 13 101 13 [2,1,0,12,8,5,0,9,7,11,6,4] [] Required := by
  refine advance 4 6 ?_ step395820
  decide +kernel

theorem step332749 : Forces 13 101 13 [2,1,0,0,8,5,12,9,7,11,6,4] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step237317 : Forces 13 101 12 [2,1,0,0,8,5,0,9,7,11,6,4] [] Required := by
  refine splitGap ?_ step332746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332747⟩, step332748⟩, True.intro⟩, True.intro⟩, step332749⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155420 : Forces 13 101 11 [2,1,0,0,8,5,0,9,7,0,6,4] [] Required := by
  refine splitGap ?_ step237313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237314⟩, step237315⟩, True.intro⟩, True.intro⟩, step237316⟩, True.intro⟩, True.intro⟩, step237317⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92157 : Forces 13 101 10 [2,1,0,0,8,5,0,9,7,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155420
  decide +kernel

theorem step92158 : Forces 13 101 10 [2,1,0,0,8,5,0,0,7,9,6,4] [] Required := by
  refine priced 10000 [(1667,p 0x5511ce60e728d1c318818c2),(1666,p 0x2678e730d1c318818c2)] ?_
  decide +kernel

theorem step44706 : Forces 13 101 9 [2,1,0,0,8,5,0,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step92153 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92154⟩, step92155⟩, True.intro⟩, True.intro⟩, step92156⟩, step92157⟩, True.intro⟩, step92158⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92159 : Forces 13 101 10 [2,1,0,0,0,5,8,0,7,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step92160 : Forces 13 101 10 [2,1,9,0,0,5,8,0,7,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step237318 : Forces 13 101 12 [2,1,0,9,0,5,8,0,7,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step237319 : Forces 13 101 12 [2,1,11,9,0,5,8,0,7,0,6,4] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e21061e3148),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step332750 : Forces 13 101 13 [2,1,0,9,11,5,8,0,7,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step332751 : Forces 13 101 13 [2,1,12,9,11,5,8,0,7,0,6,4] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step332752 : Forces 13 101 13 [2,1,0,9,11,5,8,12,7,0,6,4] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step332753 : Forces 13 101 13 [2,1,0,9,11,5,8,0,7,12,6,4] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step237320 : Forces 13 101 12 [2,1,0,9,11,5,8,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step332750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332751⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332752⟩, True.intro⟩, step332753⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237321 : Forces 13 101 12 [2,1,0,9,0,5,8,11,7,0,6,4] [] Required := by
  refine priced 10002 [(196,p 0xc98a48c520628e2d462649483c718838c2),(196,p 0x326292294822394824418820c2),(981,p 0x1931491e314824418820c2)] ?_
  decide +kernel

theorem step237322 : Forces 13 101 12 [2,1,0,9,0,5,8,0,7,11,6,4] [] Required := by
  refine priced 10003 [(556,p 0x2e4a0e25061e394824418820c2),(1111,p 0x264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step155421 : Forces 13 101 11 [2,1,0,9,0,5,8,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step237318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237319⟩, True.intro⟩, step237320⟩, True.intro⟩, True.intro⟩, step237321⟩, True.intro⟩, step237322⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92161 : Forces 13 101 10 [2,1,0,9,0,5,8,0,7,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155421
  decide +kernel

theorem step237323 : Forces 13 101 12 [2,1,0,0,9,5,8,0,7,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step237324 : Forces 13 101 12 [2,1,11,0,9,5,8,0,7,0,6,4] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step332754 : Forces 13 101 13 [2,1,0,11,9,5,8,0,7,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step332755 : Forces 13 101 13 [2,1,12,11,9,5,8,0,7,0,6,4] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step332756 : Forces 13 101 13 [2,1,0,11,9,5,8,12,7,0,6,4] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step332757 : Forces 13 101 13 [2,1,0,11,9,5,8,0,7,12,6,4] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step237325 : Forces 13 101 12 [2,1,0,11,9,5,8,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step332754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332755⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332756⟩, True.intro⟩, step332757⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step332758 : Forces 13 101 13 [2,1,0,0,9,5,8,11,7,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step332759 : Forces 13 101 13 [2,1,12,0,9,5,8,11,7,0,6,4] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step332760 : Forces 13 101 13 [2,1,0,12,9,5,8,11,7,0,6,4] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step332761 : Forces 13 101 13 [2,1,0,0,9,5,8,11,7,12,6,4] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step237326 : Forces 13 101 12 [2,1,0,0,9,5,8,11,7,0,6,4] [] Required := by
  refine splitGap ?_ step332758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332759⟩, step332760⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332761⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step332762 : Forces 13 101 13 [2,1,0,0,9,5,8,0,7,11,6,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step332763 : Forces 13 101 13 [2,1,12,0,9,5,8,0,7,11,6,4] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step332764 : Forces 13 101 13 [2,1,0,12,9,5,8,0,7,11,6,4] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step332765 : Forces 13 101 13 [2,1,0,0,9,5,8,12,7,11,6,4] [] Required := by
  refine priced 18 [(1,p 0xf2c518828c2),(1,p 0xd24418820c2),(1,p 0xb1c318818c2)] ?_
  decide +kernel

theorem step237327 : Forces 13 101 12 [2,1,0,0,9,5,8,0,7,11,6,4] [] Required := by
  refine splitGap ?_ step332762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332763⟩, step332764⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332765⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155422 : Forces 13 101 11 [2,1,0,0,9,5,8,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step237323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237324⟩, step237325⟩, True.intro⟩, True.intro⟩, True.intro⟩, step237326⟩, True.intro⟩, step237327⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92162 : Forces 13 101 10 [2,1,0,0,9,5,8,0,7,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155422
  decide +kernel

theorem step92163 : Forces 13 101 10 [2,1,0,0,0,5,8,9,7,0,6,4] [] Required := by
  refine priced 9997 [(175,p 0x19314918a40b51c528c4d134618830c2),(1053,p 0x64c524529044d24418820c2),(526,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step92164 : Forces 13 101 10 [2,1,0,0,0,5,8,0,7,9,6,4] [] Required := by
  refine priced 11 [(1,p 0x54941c420c3cd24418820c2),(1,p 0x4c941c420c3cd24418818c2)] ?_
  decide +kernel

theorem step44707 : Forces 13 101 9 [2,1,0,0,0,5,8,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step92159 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92160⟩, step92161⟩, step92162⟩, True.intro⟩, True.intro⟩, step92163⟩, True.intro⟩, step92164⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92165 : Forces 13 101 10 [2,1,0,0,0,5,0,8,7,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step92166 : Forces 13 101 10 [2,1,9,0,0,5,0,8,7,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step237328 : Forces 13 101 12 [2,1,0,9,0,5,0,8,7,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step237329 : Forces 13 101 12 [2,1,11,9,0,5,0,8,7,0,6,4] [] Required := by
  refine priced 10001 [(345,p 0xc98a48c52099273111ca40c51862883142),(689,p 0x192d4914a41320e61a3148),(690,p 0xc94a49320e61a3148)] ?_
  decide +kernel

theorem step332766 : Forces 13 101 13 [2,1,0,9,11,5,0,8,7,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step332767 : Forces 13 101 13 [2,1,12,9,11,5,0,8,7,0,6,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step332768 : Forces 13 101 13 [2,1,0,9,11,5,12,8,7,0,6,4] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step332769 : Forces 13 101 13 [2,1,0,9,11,5,0,8,7,12,6,4] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step237330 : Forces 13 101 12 [2,1,0,9,11,5,0,8,7,0,6,4] [] Required := by
  refine splitGap ?_ step332766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332767⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332768⟩, True.intro⟩, True.intro⟩, step332769⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step332770 : Forces 13 101 13 [2,1,0,9,0,5,11,8,7,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step332771 : Forces 13 101 13 [2,1,12,9,0,5,11,8,7,0,6,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step332772 : Forces 13 101 13 [2,1,0,9,12,5,11,8,7,0,6,4] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step332773 : Forces 13 101 13 [2,1,0,9,0,5,11,8,7,12,6,4] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step237331 : Forces 13 101 12 [2,1,0,9,0,5,11,8,7,0,6,4] [] Required := by
  refine splitGap ?_ step332770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332771⟩, True.intro⟩, step332772⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332773⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237332 : Forces 13 101 12 [2,1,0,9,0,5,0,8,7,11,6,4] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step155423 : Forces 13 101 11 [2,1,0,9,0,5,0,8,7,0,6,4] [] Required := by
  refine splitGap ?_ step237328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237329⟩, True.intro⟩, step237330⟩, True.intro⟩, step237331⟩, True.intro⟩, True.intro⟩, step237332⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92167 : Forces 13 101 10 [2,1,0,9,0,5,0,8,7,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155423
  decide +kernel

theorem step237333 : Forces 13 101 12 [2,1,0,0,9,5,0,8,7,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step237334 : Forces 13 101 12 [2,1,11,0,9,5,0,8,7,0,6,4] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step237335 : Forces 13 101 12 [2,1,0,11,9,5,0,8,7,0,6,4] [] Required := by
  refine priced 9997 [(278,p 0xc98a48c520b94730939441c834618830c2),(555,p 0xc98a48c520a92730939439c834618830c2)] ?_
  decide +kernel

theorem step332774 : Forces 13 101 13 [2,1,0,0,9,5,11,8,7,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step332775 : Forces 13 101 13 [2,1,12,0,9,5,11,8,7,0,6,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step332776 : Forces 13 101 13 [2,1,0,12,9,5,11,8,7,0,6,4] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step332777 : Forces 13 101 13 [2,1,0,0,9,5,11,8,7,12,6,4] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step237336 : Forces 13 101 12 [2,1,0,0,9,5,11,8,7,0,6,4] [] Required := by
  refine splitGap ?_ step332774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332775⟩, step332776⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332777⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237337 : Forces 13 101 12 [2,1,0,0,9,5,0,8,7,11,6,4] [] Required := by
  refine priced 6 [(1,p 0x1320e60e728d24418820c2)] ?_
  decide +kernel

theorem step155424 : Forces 13 101 11 [2,1,0,0,9,5,0,8,7,0,6,4] [] Required := by
  refine splitGap ?_ step237333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237334⟩, step237335⟩, True.intro⟩, True.intro⟩, step237336⟩, True.intro⟩, True.intro⟩, step237337⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92168 : Forces 13 101 10 [2,1,0,0,9,5,0,8,7,0,6,4] [] Required := by
  refine advance 10 12 ?_ step155424
  decide +kernel

theorem step92169 : Forces 13 101 10 [2,1,0,0,0,5,9,8,7,0,6,4] [] Required := by
  refine priced 9997 [(175,p 0x19314918a40b51c528c4d134618830c2),(1053,p 0x64c524529044d24418820c2),(526,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step92170 : Forces 13 101 10 [2,1,0,0,0,5,0,8,7,9,6,4] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step44708 : Forces 13 101 9 [2,1,0,0,0,5,0,8,7,0,6,4] [] Required := by
  refine splitGap ?_ step92165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92166⟩, step92167⟩, step92168⟩, True.intro⟩, step92169⟩, True.intro⟩, True.intro⟩, step92170⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44709 : Forces 13 101 9 [2,1,0,0,0,5,0,0,7,8,6,4] [] Required := by
  refine priced 5 [(1,p 0xaa241cc3cd24418818c2)] ?_
  decide +kernel

theorem step19846 : Forces 13 101 8 [2,1,0,0,0,5,0,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step44703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44704⟩, step44705⟩, step44706⟩, True.intro⟩, step44707⟩, step44708⟩, True.intro⟩, step44709⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44710 : Forces 13 101 9 [2,1,0,0,0,5,0,0,0,7,6,4] [8] Required := by
  refine priced 18 [(1,p 0x32ca649cc44f2c518828c2),(1,p 0x329a641cc3cd24418820c2),(1,p 0x269a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step44711 : Forces 13 101 9 [2,1,8,0,0,5,0,0,0,7,6,4] [] Required := by
  refine priced 10002 [(1071,p 0x195511ce61a58841842082102),(358,p 0x1544f1ce61a58841842082102),(2857,p 0x1344f1ce61a2108)] ?_
  decide +kernel

theorem step92171 : Forces 13 101 10 [2,1,0,8,0,5,0,0,0,7,6,4] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step92172 : Forces 13 101 10 [2,1,9,8,0,5,0,0,0,7,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step92173 : Forces 13 101 10 [2,1,0,8,9,5,0,0,0,7,6,4] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step237338 : Forces 13 101 12 [2,1,0,8,0,5,9,0,0,7,6,4] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step237339 : Forces 13 101 12 [2,1,11,8,0,5,9,0,0,7,6,4] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step332778 : Forces 13 101 13 [2,1,0,8,11,5,9,0,0,7,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step332779 : Forces 13 101 13 [2,1,12,8,11,5,9,0,0,7,6,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step443219 : Forces 13 101 16 [2,1,0,8,11,5,9,12,0,7,6,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step443220 : Forces 13 101 16 [2,1,15,8,11,5,9,12,0,7,6,4] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step450862 : Forces 13 101 19 [2,1,0,8,11,5,9,12,15,7,6,4] [18] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step450863 : Forces 13 101 19 [2,1,18,8,11,5,9,12,15,7,6,4] [] Required := by
  refine collision 0 5 7 11 40 ?_
  decide +kernel

theorem step450443 : Forces 13 101 18 [2,1,0,8,11,5,9,12,15,7,6,4] [] Required := by
  refine splitGap ?_ step450862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450863⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step448912 : Forces 13 101 17 [2,1,0,8,11,5,9,12,15,7,6,4] [] Required := by
  refine advance 9 12 ?_ step450443
  decide +kernel

theorem step443221 : Forces 13 101 16 [2,1,0,8,11,5,9,12,15,7,6,4] [] Required := by
  refine advance 4 6 ?_ step448912
  decide +kernel

theorem step429008 : Forces 13 101 15 [2,1,0,8,11,5,9,12,0,7,6,4] [] Required := by
  refine splitGap ?_ step443219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step443220⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443221⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395821 : Forces 13 101 14 [2,1,0,8,11,5,9,12,0,7,6,4] [] Required := by
  refine advance 5 7 ?_ step429008
  decide +kernel

theorem step332780 : Forces 13 101 13 [2,1,0,8,11,5,9,12,0,7,6,4] [] Required := by
  refine advance 9 11 ?_ step395821
  decide +kernel

theorem step332781 : Forces 13 101 13 [2,1,0,8,11,5,9,0,12,7,6,4] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step237340 : Forces 13 101 12 [2,1,0,8,11,5,9,0,0,7,6,4] [] Required := by
  refine splitGap ?_ step332778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332779⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332780⟩, step332781⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step332782 : Forces 13 101 13 [2,1,0,8,0,5,9,11,0,7,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step332783 : Forces 13 101 13 [2,1,12,8,0,5,9,11,0,7,6,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step332784 : Forces 13 101 13 [2,1,0,8,12,5,9,11,0,7,6,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step332785 : Forces 13 101 13 [2,1,0,8,0,5,9,11,12,7,6,4] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step237341 : Forces 13 101 12 [2,1,0,8,0,5,9,11,0,7,6,4] [] Required := by
  refine splitGap ?_ step332782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332783⟩, True.intro⟩, step332784⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332785⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237342 : Forces 13 101 12 [2,1,0,8,0,5,9,0,11,7,6,4] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step155425 : Forces 13 101 11 [2,1,0,8,0,5,9,0,0,7,6,4] [] Required := by
  refine splitGap ?_ step237338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237339⟩, True.intro⟩, step237340⟩, True.intro⟩, True.intro⟩, step237341⟩, step237342⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92174 : Forces 13 101 10 [2,1,0,8,0,5,9,0,0,7,6,4] [] Required := by
  refine advance 10 12 ?_ step155425
  decide +kernel

theorem step237343 : Forces 13 101 12 [2,1,0,8,0,5,0,9,0,7,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step237344 : Forces 13 101 12 [2,1,11,8,0,5,0,9,0,7,6,4] [] Required := by
  refine priced 5 [(1,p 0xc92941120e61a3148),(1,p 0x739c294a)] ?_
  decide +kernel

theorem step332786 : Forces 13 101 13 [2,1,0,8,11,5,0,9,0,7,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step332787 : Forces 13 101 13 [2,1,12,8,11,5,0,9,0,7,6,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step332788 : Forces 13 101 13 [2,1,0,8,11,5,12,9,0,7,6,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step332789 : Forces 13 101 13 [2,1,0,8,11,5,0,9,12,7,6,4] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step237345 : Forces 13 101 12 [2,1,0,8,11,5,0,9,0,7,6,4] [] Required := by
  refine splitGap ?_ step332786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332787⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332788⟩, True.intro⟩, step332789⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step332790 : Forces 13 101 13 [2,1,0,8,0,5,11,9,0,7,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step332791 : Forces 13 101 13 [2,1,12,8,0,5,11,9,0,7,6,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step332792 : Forces 13 101 13 [2,1,0,8,12,5,11,9,0,7,6,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step332793 : Forces 13 101 13 [2,1,0,8,0,5,11,9,12,7,6,4] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step237346 : Forces 13 101 12 [2,1,0,8,0,5,11,9,0,7,6,4] [] Required := by
  refine splitGap ?_ step332790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332791⟩, True.intro⟩, step332792⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332793⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237347 : Forces 13 101 12 [2,1,0,8,0,5,0,9,11,7,6,4] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step155426 : Forces 13 101 11 [2,1,0,8,0,5,0,9,0,7,6,4] [] Required := by
  refine splitGap ?_ step237343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237344⟩, True.intro⟩, step237345⟩, True.intro⟩, step237346⟩, True.intro⟩, step237347⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92175 : Forces 13 101 10 [2,1,0,8,0,5,0,9,0,7,6,4] [] Required := by
  refine advance 10 12 ?_ step155426
  decide +kernel

theorem step92176 : Forces 13 101 10 [2,1,0,8,0,5,0,0,9,7,6,4] [] Required := by
  refine priced 10002 [(1667,p 0x55320e61e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step44712 : Forces 13 101 9 [2,1,0,8,0,5,0,0,0,7,6,4] [] Required := by
  refine splitGap ?_ step92171 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92172⟩, True.intro⟩, step92173⟩, True.intro⟩, step92174⟩, step92175⟩, step92176⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44713 : Forces 13 101 9 [2,1,0,0,8,5,0,0,0,7,6,4] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step44714 : Forces 13 101 9 [2,1,0,0,0,5,8,0,0,7,6,4] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step92177 : Forces 13 101 10 [2,1,0,0,0,5,0,8,0,7,6,4] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step92178 : Forces 13 101 10 [2,1,9,0,0,5,0,8,0,7,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step237348 : Forces 13 101 12 [2,1,0,9,0,5,0,8,0,7,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step237349 : Forces 13 101 12 [2,1,11,9,0,5,0,8,0,7,6,4] [] Required := by
  refine priced 5 [(1,p 0xc92941120e61a3148),(1,p 0x739c294a)] ?_
  decide +kernel

theorem step332794 : Forces 13 101 13 [2,1,0,9,11,5,0,8,0,7,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step332795 : Forces 13 101 13 [2,1,12,9,11,5,0,8,0,7,6,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step332796 : Forces 13 101 13 [2,1,0,9,11,5,12,8,0,7,6,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step332797 : Forces 13 101 13 [2,1,0,9,11,5,0,8,12,7,6,4] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step237350 : Forces 13 101 12 [2,1,0,9,11,5,0,8,0,7,6,4] [] Required := by
  refine splitGap ?_ step332794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332795⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332796⟩, True.intro⟩, step332797⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step332798 : Forces 13 101 13 [2,1,0,9,0,5,11,8,0,7,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step332799 : Forces 13 101 13 [2,1,12,9,0,5,11,8,0,7,6,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step332800 : Forces 13 101 13 [2,1,0,9,12,5,11,8,0,7,6,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step332801 : Forces 13 101 13 [2,1,0,9,0,5,11,8,12,7,6,4] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step237351 : Forces 13 101 12 [2,1,0,9,0,5,11,8,0,7,6,4] [] Required := by
  refine splitGap ?_ step332798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332799⟩, True.intro⟩, step332800⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332801⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237352 : Forces 13 101 12 [2,1,0,9,0,5,0,8,11,7,6,4] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step155427 : Forces 13 101 11 [2,1,0,9,0,5,0,8,0,7,6,4] [] Required := by
  refine splitGap ?_ step237348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237349⟩, True.intro⟩, step237350⟩, True.intro⟩, step237351⟩, True.intro⟩, step237352⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92179 : Forces 13 101 10 [2,1,0,9,0,5,0,8,0,7,6,4] [] Required := by
  refine advance 10 12 ?_ step155427
  decide +kernel

theorem step237353 : Forces 13 101 12 [2,1,0,0,9,5,0,8,0,7,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step237354 : Forces 13 101 12 [2,1,11,0,9,5,0,8,0,7,6,4] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step332802 : Forces 13 101 13 [2,1,0,11,9,5,0,8,0,7,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step332803 : Forces 13 101 13 [2,1,12,11,9,5,0,8,0,7,6,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step332804 : Forces 13 101 13 [2,1,0,11,9,5,12,8,0,7,6,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step332805 : Forces 13 101 13 [2,1,0,11,9,5,0,8,12,7,6,4] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step237355 : Forces 13 101 12 [2,1,0,11,9,5,0,8,0,7,6,4] [] Required := by
  refine splitGap ?_ step332802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332803⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332804⟩, True.intro⟩, step332805⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step237356 : Forces 13 101 12 [2,1,0,0,9,5,11,8,0,7,6,4] [] Required := by
  refine priced 3 [(1,p 0xa92940d1c318818c2)] ?_
  decide +kernel

theorem step237357 : Forces 13 101 12 [2,1,0,0,9,5,0,8,11,7,6,4] [] Required := by
  refine priced 6 [(1,p 0x1320e60e728d24418820c2)] ?_
  decide +kernel

theorem step155428 : Forces 13 101 11 [2,1,0,0,9,5,0,8,0,7,6,4] [] Required := by
  refine splitGap ?_ step237353 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step237354⟩, step237355⟩, True.intro⟩, True.intro⟩, step237356⟩, True.intro⟩, step237357⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92180 : Forces 13 101 10 [2,1,0,0,9,5,0,8,0,7,6,4] [] Required := by
  refine advance 10 12 ?_ step155428
  decide +kernel

theorem step92181 : Forces 13 101 10 [2,1,0,0,0,5,9,8,0,7,6,4] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step92182 : Forces 13 101 10 [2,1,0,0,0,5,0,8,9,7,6,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step44715 : Forces 13 101 9 [2,1,0,0,0,5,0,8,0,7,6,4] [] Required := by
  refine splitGap ?_ step92177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92178⟩, step92179⟩, step92180⟩, True.intro⟩, step92181⟩, True.intro⟩, step92182⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44716 : Forces 13 101 9 [2,1,0,0,0,5,0,0,8,7,6,4] [] Required := by
  refine priced 10001 [(484,p 0xba641cc3cf24418820c2),(161,p 0xba241cc3cd24418820c2),(161,p 0xaa241cc3cd24418820c2),(323,p 0xaa241cc3cd24418818c2),(323,p 0xaa239cc3cd24418818c2),(161,p 0x9a239cc3cd1c318818c2),(484,p 0x9a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step19847 : Forces 13 101 8 [2,1,0,0,0,5,0,0,0,7,6,4] [] Required := by
  refine splitGap ?_ step44710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44711⟩, step44712⟩, step44713⟩, True.intro⟩, step44714⟩, step44715⟩, step44716⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9002 : Forces 13 101 7 [2,1,0,0,0,0,5,0,0,0,0,4] [6] Required := by
  refine priced 18 [(1,p 0x32cb2c92839344f2c518828c2),(1,p 0x32cb299283913cd24418820c2),(1,p 0x32ca6990838f34b1c318818c2)] ?_
  decide +kernel

theorem step9003 : Forces 13 101 7 [2,1,6,0,0,0,5,0,0,0,0,4] [] Required := by
  refine priced 9999 [(769,p 0x1965954941c89e58a41852082902),(769,p 0x196554c841c89e58841842082102),(770,p 0x6554d121071e294a),(769,p 0x1755321081a294a)] ?_
  decide +kernel

end Pure13L101
