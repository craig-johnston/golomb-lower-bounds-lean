import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step44059 : Forces 13 101 9 [2,1,0,0,6,0,7,0,0,0,4,5] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step44060 : Forces 13 101 9 [2,1,8,0,6,0,7,0,0,0,4,5] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

theorem step44061 : Forces 13 101 9 [2,1,0,8,6,0,7,0,0,0,4,5] [] Required := by
  refine priced 9 [(1,p 0x32cae4a0e44831439882c518828c2),(1,p 0x154c8420318c)] ?_
  decide +kernel

theorem step154296 : Forces 13 101 11 [2,1,0,0,6,8,7,0,0,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step154297 : Forces 13 101 11 [2,1,10,0,6,8,7,0,0,0,4,5] [] Required := by
  refine priced 9999 [(476,p 0x19653250712830841478c41852082902),(2381,p 0x65344841c2908),(1905,p 0x264210),(2381,p 0x4a52)] ?_
  decide +kernel

theorem step235665 : Forces 13 101 12 [2,1,0,10,6,8,7,0,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xcb2c928389418420a2c518828c2),(1,p 0x6594c941c420c24418820c2),(1,p 0x329a6420e1c318818c2)] ?_
  decide +kernel

theorem step235666 : Forces 13 101 12 [2,1,11,10,6,8,7,0,0,0,4,5] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step235667 : Forces 13 101 12 [2,1,0,10,6,8,7,11,0,0,4,5] [] Required := by
  refine priced 33 [(2,p 0x65931281693894984a4a34618830c2),(1,p 0x1964a4a04a4e2c518828c2)] ?_
  decide +kernel

theorem step331292 : Forces 13 101 13 [2,1,0,10,6,8,7,0,11,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step331293 : Forces 13 101 13 [2,1,12,10,6,8,7,0,11,0,4,5] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step331294 : Forces 13 101 13 [2,1,0,10,6,8,7,12,11,0,4,5] [] Required := by
  refine priced 12 [(1,p 0xc98a48c5205a8e34618830c2)] ?_
  decide +kernel

theorem step331295 : Forces 13 101 13 [2,1,0,10,6,8,7,0,11,12,4,5] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step235668 : Forces 13 101 12 [2,1,0,10,6,8,7,0,11,0,4,5] [] Required := by
  refine splitGap ?_ step331292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331293⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331294⟩, True.intro⟩, step331295⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235669 : Forces 13 101 12 [2,1,0,10,6,8,7,0,0,11,4,5] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step154298 : Forces 13 101 11 [2,1,0,10,6,8,7,0,0,0,4,5] [] Required := by
  refine splitGap ?_ step235665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235666⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step235667⟩, step235668⟩, step235669⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235670 : Forces 13 101 12 [2,1,0,0,6,8,7,10,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step235671 : Forces 13 101 12 [2,1,11,0,6,8,7,10,0,0,4,5] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step235672 : Forces 13 101 12 [2,1,0,11,6,8,7,10,0,0,4,5] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step235673 : Forces 13 101 12 [2,1,0,0,6,8,7,10,11,0,4,5] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step235674 : Forces 13 101 12 [2,1,0,0,6,8,7,10,0,11,4,5] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step154299 : Forces 13 101 11 [2,1,0,0,6,8,7,10,0,0,4,5] [] Required := by
  refine splitGap ?_ step235670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235671⟩, step235672⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step235673⟩, step235674⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235675 : Forces 13 101 12 [2,1,0,0,6,8,7,0,10,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step235676 : Forces 13 101 12 [2,1,11,0,6,8,7,0,10,0,4,5] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step331296 : Forces 13 101 13 [2,1,0,11,6,8,7,0,10,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step331297 : Forces 13 101 13 [2,1,12,11,6,8,7,0,10,0,4,5] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step331298 : Forces 13 101 13 [2,1,0,11,6,8,7,12,10,0,4,5] [] Required := by
  refine priced 12 [(1,p 0xc98a48c5205a8e34618830c2)] ?_
  decide +kernel

theorem step331299 : Forces 13 101 13 [2,1,0,11,6,8,7,0,10,12,4,5] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step235677 : Forces 13 101 12 [2,1,0,11,6,8,7,0,10,0,4,5] [] Required := by
  refine splitGap ?_ step331296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331297⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331298⟩, True.intro⟩, step331299⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235678 : Forces 13 101 12 [2,1,0,0,6,8,7,11,10,0,4,5] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step235679 : Forces 13 101 12 [2,1,0,0,6,8,7,0,10,11,4,5] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step154300 : Forces 13 101 11 [2,1,0,0,6,8,7,0,10,0,4,5] [] Required := by
  refine splitGap ?_ step235675 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235676⟩, step235677⟩, True.intro⟩, True.intro⟩, True.intro⟩, step235678⟩, True.intro⟩, step235679⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154301 : Forces 13 101 11 [2,1,0,0,6,8,7,0,0,10,4,5] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step91168 : Forces 13 101 10 [2,1,0,0,6,8,7,0,0,0,4,5] [] Required := by
  refine splitGap ?_ step154296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154297⟩, step154298⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154299⟩, step154300⟩, step154301⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44062 : Forces 13 101 9 [2,1,0,0,6,8,7,0,0,0,4,5] [] Required := by
  refine advance 10 12 ?_ step91168
  decide +kernel

theorem step154302 : Forces 13 101 11 [2,1,0,0,6,0,7,8,0,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step154303 : Forces 13 101 11 [2,1,10,0,6,0,7,8,0,0,4,5] [] Required := by
  refine priced 1 [(1,p 0xa9294863182108)] ?_
  decide +kernel

theorem step235680 : Forces 13 101 12 [2,1,0,10,6,0,7,8,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step235681 : Forces 13 101 12 [2,1,11,10,6,0,7,8,0,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step331300 : Forces 13 101 13 [2,1,0,10,6,11,7,8,0,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step331301 : Forces 13 101 13 [2,1,12,10,6,11,7,8,0,0,4,5] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step331302 : Forces 13 101 13 [2,1,0,10,6,11,7,8,12,0,4,5] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step331303 : Forces 13 101 13 [2,1,0,10,6,11,7,8,0,12,4,5] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step235682 : Forces 13 101 12 [2,1,0,10,6,11,7,8,0,0,4,5] [] Required := by
  refine splitGap ?_ step331300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331301⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331302⟩, step331303⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235683 : Forces 13 101 12 [2,1,0,10,6,0,7,8,11,0,4,5] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c831439882c518828c2)] ?_
  decide +kernel

theorem step235684 : Forces 13 101 12 [2,1,0,10,6,0,7,8,0,11,4,5] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step154304 : Forces 13 101 11 [2,1,0,10,6,0,7,8,0,0,4,5] [] Required := by
  refine splitGap ?_ step235680 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235681⟩, True.intro⟩, True.intro⟩, step235682⟩, True.intro⟩, True.intro⟩, step235683⟩, step235684⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235685 : Forces 13 101 12 [2,1,0,0,6,10,7,8,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step235686 : Forces 13 101 12 [2,1,11,0,6,10,7,8,0,0,4,5] [] Required := by
  refine priced 1 [(1,p 0x5494a42108)] ?_
  decide +kernel

theorem step235687 : Forces 13 101 12 [2,1,0,11,6,10,7,8,0,0,4,5] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step331304 : Forces 13 101 13 [2,1,0,0,6,10,7,8,11,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step331305 : Forces 13 101 13 [2,1,12,0,6,10,7,8,11,0,4,5] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step331306 : Forces 13 101 13 [2,1,0,12,6,10,7,8,11,0,4,5] [] Required := by
  refine priced 9996 [(333,p 0xc98a48c520628e3c718838c2),(500,p 0xc98a48c520628e34518828c2)] ?_
  decide +kernel

theorem step331307 : Forces 13 101 13 [2,1,0,0,6,10,7,8,11,12,4,5] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step235688 : Forces 13 101 12 [2,1,0,0,6,10,7,8,11,0,4,5] [] Required := by
  refine splitGap ?_ step331304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331305⟩, step331306⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331307⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235689 : Forces 13 101 12 [2,1,0,0,6,10,7,8,0,11,4,5] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step154305 : Forces 13 101 11 [2,1,0,0,6,10,7,8,0,0,4,5] [] Required := by
  refine splitGap ?_ step235685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235686⟩, step235687⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step235688⟩, step235689⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235690 : Forces 13 101 12 [2,1,0,0,6,0,7,8,10,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step395436 : Forces 13 101 14 [2,1,11,0,6,0,7,8,10,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step395437 : Forces 13 101 14 [2,1,11,13,6,0,7,8,10,0,4,5] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step448889 : Forces 13 101 17 [2,1,11,0,6,13,7,8,10,0,4,5] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step448890 : Forces 13 101 17 [2,1,11,16,6,13,7,8,10,0,4,5] [] Required := by
  refine collision 1 4 5 8 28 ?_
  decide +kernel

theorem step448891 : Forces 13 101 17 [2,1,11,0,6,13,7,8,10,16,4,5] [] Required := by
  refine collision 6 9 9 12 25 ?_
  decide +kernel

theorem step443120 : Forces 13 101 16 [2,1,11,0,6,13,7,8,10,0,4,5] [] Required := by
  refine splitGap ?_ step448889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step448890⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448891⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step428841 : Forces 13 101 15 [2,1,11,0,6,13,7,8,10,0,4,5] [] Required := by
  refine advance 6 8 ?_ step443120
  decide +kernel

theorem step395438 : Forces 13 101 14 [2,1,11,0,6,13,7,8,10,0,4,5] [] Required := by
  refine advance 0 3 ?_ step428841
  decide +kernel

theorem step395439 : Forces 13 101 14 [2,1,11,0,6,0,7,8,10,13,4,5] [] Required := by
  refine priced 9 [(1,p 0x4c831468a41852082902),(1,p 0x318c)] ?_
  decide +kernel

theorem step331308 : Forces 13 101 13 [2,1,11,0,6,0,7,8,10,0,4,5] [] Required := by
  refine splitGap ?_ step395436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step395437⟩, True.intro⟩, step395438⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395439⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235691 : Forces 13 101 12 [2,1,11,0,6,0,7,8,10,0,4,5] [] Required := by
  refine advance 1 3 ?_ step331308
  decide +kernel

theorem step235692 : Forces 13 101 12 [2,1,0,11,6,0,7,8,10,0,4,5] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c831439882c518828c2)] ?_
  decide +kernel

theorem step235693 : Forces 13 101 12 [2,1,0,0,6,11,7,8,10,0,4,5] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step235694 : Forces 13 101 12 [2,1,0,0,6,0,7,8,10,11,4,5] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step154306 : Forces 13 101 11 [2,1,0,0,6,0,7,8,10,0,4,5] [] Required := by
  refine splitGap ?_ step235690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235691⟩, step235692⟩, True.intro⟩, step235693⟩, True.intro⟩, True.intro⟩, True.intro⟩, step235694⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235695 : Forces 13 101 12 [2,1,0,0,6,0,7,8,0,10,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step235696 : Forces 13 101 12 [2,1,11,0,6,0,7,8,0,10,4,5] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step331309 : Forces 13 101 13 [2,1,0,11,6,0,7,8,0,10,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step331310 : Forces 13 101 13 [2,1,12,11,6,0,7,8,0,10,4,5] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step331311 : Forces 13 101 13 [2,1,0,11,6,12,7,8,0,10,4,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step331312 : Forces 13 101 13 [2,1,0,11,6,0,7,8,12,10,4,5] [] Required := by
  refine priced 9999 [(833,p 0x4c831439882c518828c2),(834,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step235697 : Forces 13 101 12 [2,1,0,11,6,0,7,8,0,10,4,5] [] Required := by
  refine splitGap ?_ step331309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331310⟩, True.intro⟩, True.intro⟩, step331311⟩, True.intro⟩, True.intro⟩, step331312⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step331313 : Forces 13 101 13 [2,1,0,0,6,11,7,8,0,10,4,5] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step331314 : Forces 13 101 13 [2,1,12,0,6,11,7,8,0,10,4,5] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step331315 : Forces 13 101 13 [2,1,0,12,6,11,7,8,0,10,4,5] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step331316 : Forces 13 101 13 [2,1,0,0,6,11,7,8,12,10,4,5] [] Required := by
  refine collision 5 8 8 11 26 ?_
  decide +kernel

theorem step235698 : Forces 13 101 12 [2,1,0,0,6,11,7,8,0,10,4,5] [] Required := by
  refine splitGap ?_ step331313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331314⟩, step331315⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331316⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235699 : Forces 13 101 12 [2,1,0,0,6,0,7,8,11,10,4,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step154307 : Forces 13 101 11 [2,1,0,0,6,0,7,8,0,10,4,5] [] Required := by
  refine splitGap ?_ step235695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235696⟩, step235697⟩, True.intro⟩, step235698⟩, True.intro⟩, True.intro⟩, step235699⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91169 : Forces 13 101 10 [2,1,0,0,6,0,7,8,0,0,4,5] [] Required := by
  refine splitGap ?_ step154302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154303⟩, step154304⟩, True.intro⟩, step154305⟩, True.intro⟩, True.intro⟩, step154306⟩, step154307⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44063 : Forces 13 101 9 [2,1,0,0,6,0,7,8,0,0,4,5] [] Required := by
  refine advance 10 12 ?_ step91169
  decide +kernel

theorem step154308 : Forces 13 101 11 [2,1,0,0,6,0,7,0,8,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step331317 : Forces 13 101 13 [2,1,10,0,6,0,7,0,8,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step331318 : Forces 13 101 13 [2,1,10,12,6,0,7,0,8,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step428842 : Forces 13 101 15 [2,1,10,0,6,12,7,0,8,0,4,5] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step428843 : Forces 13 101 15 [2,1,10,14,6,12,7,0,8,0,4,5] [] Required := by
  refine collision 1 4 4 7 25 ?_
  decide +kernel

theorem step443121 : Forces 13 101 16 [2,1,10,0,6,12,7,14,8,0,4,5] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step443122 : Forces 13 101 16 [2,1,10,15,6,12,7,14,8,0,4,5] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step443123 : Forces 13 101 16 [2,1,10,0,6,12,7,14,8,15,4,5] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step428844 : Forces 13 101 15 [2,1,10,0,6,12,7,14,8,0,4,5] [] Required := by
  refine splitGap ?_ step443121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443122⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443123⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step428845 : Forces 13 101 15 [2,1,10,0,6,12,7,0,8,14,4,5] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step395440 : Forces 13 101 14 [2,1,10,0,6,12,7,0,8,0,4,5] [] Required := by
  refine splitGap ?_ step428842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step428843⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428844⟩, True.intro⟩, step428845⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step331319 : Forces 13 101 13 [2,1,10,0,6,12,7,0,8,0,4,5] [] Required := by
  refine advance 0 3 ?_ step395440
  decide +kernel

theorem step428846 : Forces 13 101 15 [2,1,10,0,6,0,7,12,8,0,4,5] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step428847 : Forces 13 101 15 [2,1,10,14,6,0,7,12,8,0,4,5] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step428848 : Forces 13 101 15 [2,1,10,0,6,14,7,12,8,0,4,5] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step428849 : Forces 13 101 15 [2,1,10,0,6,0,7,12,8,14,4,5] [] Required := by
  refine priced 8 [(1,p 0x44731458a41852082902)] ?_
  decide +kernel

theorem step395441 : Forces 13 101 14 [2,1,10,0,6,0,7,12,8,0,4,5] [] Required := by
  refine splitGap ?_ step428846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step428847⟩, True.intro⟩, step428848⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428849⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step331320 : Forces 13 101 13 [2,1,10,0,6,0,7,12,8,0,4,5] [] Required := by
  refine advance 0 3 ?_ step395441
  decide +kernel

theorem step331321 : Forces 13 101 13 [2,1,10,0,6,0,7,0,8,12,4,5] [] Required := by
  refine priced 1 [(1,p 0x1084063182108)] ?_
  decide +kernel

theorem step235700 : Forces 13 101 12 [2,1,10,0,6,0,7,0,8,0,4,5] [] Required := by
  refine splitGap ?_ step331317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step331318⟩, True.intro⟩, step331319⟩, True.intro⟩, step331320⟩, True.intro⟩, step331321⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154309 : Forces 13 101 11 [2,1,10,0,6,0,7,0,8,0,4,5] [] Required := by
  refine advance 1 3 ?_ step235700
  decide +kernel

theorem step235701 : Forces 13 101 12 [2,1,0,10,6,0,7,0,8,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step235702 : Forces 13 101 12 [2,1,11,10,6,0,7,0,8,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step331322 : Forces 13 101 13 [2,1,0,10,6,11,7,0,8,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step331323 : Forces 13 101 13 [2,1,12,10,6,11,7,0,8,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step331324 : Forces 13 101 13 [2,1,0,10,6,11,7,12,8,0,4,5] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step331325 : Forces 13 101 13 [2,1,0,10,6,11,7,0,8,12,4,5] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step235703 : Forces 13 101 12 [2,1,0,10,6,11,7,0,8,0,4,5] [] Required := by
  refine splitGap ?_ step331322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331323⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331324⟩, True.intro⟩, step331325⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235704 : Forces 13 101 12 [2,1,0,10,6,0,7,11,8,0,4,5] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c831439882c518828c2)] ?_
  decide +kernel

theorem step331326 : Forces 13 101 13 [2,1,0,10,6,0,7,0,8,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step331327 : Forces 13 101 13 [2,1,12,10,6,0,7,0,8,11,4,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step331328 : Forces 13 101 13 [2,1,0,10,6,12,7,0,8,11,4,5] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step331329 : Forces 13 101 13 [2,1,0,10,6,0,7,12,8,11,4,5] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step235705 : Forces 13 101 12 [2,1,0,10,6,0,7,0,8,11,4,5] [] Required := by
  refine splitGap ?_ step331326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331327⟩, True.intro⟩, True.intro⟩, step331328⟩, True.intro⟩, step331329⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154310 : Forces 13 101 11 [2,1,0,10,6,0,7,0,8,0,4,5] [] Required := by
  refine splitGap ?_ step235701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235702⟩, True.intro⟩, True.intro⟩, step235703⟩, True.intro⟩, step235704⟩, True.intro⟩, step235705⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235706 : Forces 13 101 12 [2,1,0,0,6,10,7,0,8,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step395442 : Forces 13 101 14 [2,1,11,0,6,10,7,0,8,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step395443 : Forces 13 101 14 [2,1,11,13,6,10,7,0,8,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step443124 : Forces 13 101 16 [2,1,11,0,6,10,7,13,8,0,4,5] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step443125 : Forces 13 101 16 [2,1,11,15,6,10,7,13,8,0,4,5] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step443126 : Forces 13 101 16 [2,1,11,0,6,10,7,13,8,15,4,5] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step428850 : Forces 13 101 15 [2,1,11,0,6,10,7,13,8,0,4,5] [] Required := by
  refine splitGap ?_ step443124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443125⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443126⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395444 : Forces 13 101 14 [2,1,11,0,6,10,7,13,8,0,4,5] [] Required := by
  refine advance 0 3 ?_ step428850
  decide +kernel

theorem step395445 : Forces 13 101 14 [2,1,11,0,6,10,7,0,8,13,4,5] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step331330 : Forces 13 101 13 [2,1,11,0,6,10,7,0,8,0,4,5] [] Required := by
  refine splitGap ?_ step395442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step395443⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395444⟩, True.intro⟩, step395445⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235707 : Forces 13 101 12 [2,1,11,0,6,10,7,0,8,0,4,5] [] Required := by
  refine advance 1 3 ?_ step331330
  decide +kernel

theorem step235708 : Forces 13 101 12 [2,1,0,11,6,10,7,0,8,0,4,5] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step331331 : Forces 13 101 13 [2,1,0,0,6,10,7,11,8,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step428851 : Forces 13 101 15 [2,1,12,0,6,10,7,11,8,0,4,5] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step428852 : Forces 13 101 15 [2,1,12,14,6,10,7,11,8,0,4,5] [] Required := by
  refine collision 2 4 6 9 26 ?_
  decide +kernel

theorem step428853 : Forces 13 101 15 [2,1,12,0,6,10,7,11,8,14,4,5] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step395446 : Forces 13 101 14 [2,1,12,0,6,10,7,11,8,0,4,5] [] Required := by
  refine splitGap ?_ step428851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step428852⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428853⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step331332 : Forces 13 101 13 [2,1,12,0,6,10,7,11,8,0,4,5] [] Required := by
  refine advance 1 3 ?_ step395446
  decide +kernel

theorem step331333 : Forces 13 101 13 [2,1,0,12,6,10,7,11,8,0,4,5] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step331334 : Forces 13 101 13 [2,1,0,0,6,10,7,11,8,12,4,5] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step235709 : Forces 13 101 12 [2,1,0,0,6,10,7,11,8,0,4,5] [] Required := by
  refine splitGap ?_ step331331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331332⟩, step331333⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step331334⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235710 : Forces 13 101 12 [2,1,0,0,6,10,7,0,8,11,4,5] [] Required := by
  refine collision 4 7 8 11 23 ?_
  decide +kernel

theorem step154311 : Forces 13 101 11 [2,1,0,0,6,10,7,0,8,0,4,5] [] Required := by
  refine splitGap ?_ step235706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235707⟩, step235708⟩, True.intro⟩, True.intro⟩, True.intro⟩, step235709⟩, True.intro⟩, step235710⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235711 : Forces 13 101 12 [2,1,0,0,6,0,7,10,8,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step395447 : Forces 13 101 14 [2,1,11,0,6,0,7,10,8,0,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step395448 : Forces 13 101 14 [2,1,11,13,6,0,7,10,8,0,4,5] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step443127 : Forces 13 101 16 [2,1,11,0,6,13,7,10,8,0,4,5] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step443128 : Forces 13 101 16 [2,1,11,15,6,13,7,10,8,0,4,5] [] Required := by
  refine collision 2 4 4 7 26 ?_
  decide +kernel

theorem step443129 : Forces 13 101 16 [2,1,11,0,6,13,7,10,8,15,4,5] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step428854 : Forces 13 101 15 [2,1,11,0,6,13,7,10,8,0,4,5] [] Required := by
  refine splitGap ?_ step443127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step443128⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step443129⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395449 : Forces 13 101 14 [2,1,11,0,6,13,7,10,8,0,4,5] [] Required := by
  refine advance 0 3 ?_ step428854
  decide +kernel

theorem step395450 : Forces 13 101 14 [2,1,11,0,6,0,7,10,8,13,4,5] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step331335 : Forces 13 101 13 [2,1,11,0,6,0,7,10,8,0,4,5] [] Required := by
  refine splitGap ?_ step395447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step395448⟩, True.intro⟩, step395449⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395450⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235712 : Forces 13 101 12 [2,1,11,0,6,0,7,10,8,0,4,5] [] Required := by
  refine advance 1 3 ?_ step331335
  decide +kernel

theorem step235713 : Forces 13 101 12 [2,1,0,11,6,0,7,10,8,0,4,5] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step235714 : Forces 13 101 12 [2,1,0,0,6,11,7,10,8,0,4,5] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step235715 : Forces 13 101 12 [2,1,0,0,6,0,7,10,8,11,4,5] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step154312 : Forces 13 101 11 [2,1,0,0,6,0,7,10,8,0,4,5] [] Required := by
  refine splitGap ?_ step235711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235712⟩, step235713⟩, True.intro⟩, step235714⟩, True.intro⟩, True.intro⟩, True.intro⟩, step235715⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235716 : Forces 13 101 12 [2,1,0,0,6,0,7,0,8,10,4,5] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step235717 : Forces 13 101 12 [2,1,11,0,6,0,7,0,8,10,4,5] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step331336 : Forces 13 101 13 [2,1,0,11,6,0,7,0,8,10,4,5] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step331337 : Forces 13 101 13 [2,1,12,11,6,0,7,0,8,10,4,5] [] Required := by
  refine priced 18 [(1,p 0x324a0e4c83143988),(1,p 0x264a0e4473143188),(1,p 0x1321071e318a)] ?_
  decide +kernel

theorem step331338 : Forces 13 101 13 [2,1,0,11,6,12,7,0,8,10,4,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step331339 : Forces 13 101 13 [2,1,0,11,6,0,7,12,8,10,4,5] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step235718 : Forces 13 101 12 [2,1,0,11,6,0,7,0,8,10,4,5] [] Required := by
  refine splitGap ?_ step331336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step331337⟩, True.intro⟩, True.intro⟩, step331338⟩, True.intro⟩, step331339⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235719 : Forces 13 101 12 [2,1,0,0,6,11,7,0,8,10,4,5] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step235720 : Forces 13 101 12 [2,1,0,0,6,0,7,11,8,10,4,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step154313 : Forces 13 101 11 [2,1,0,0,6,0,7,0,8,10,4,5] [] Required := by
  refine splitGap ?_ step235716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235717⟩, step235718⟩, True.intro⟩, step235719⟩, True.intro⟩, step235720⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91170 : Forces 13 101 10 [2,1,0,0,6,0,7,0,8,0,4,5] [] Required := by
  refine splitGap ?_ step154308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154309⟩, step154310⟩, True.intro⟩, step154311⟩, True.intro⟩, step154312⟩, True.intro⟩, step154313⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44064 : Forces 13 101 9 [2,1,0,0,6,0,7,0,8,0,4,5] [] Required := by
  refine advance 10 12 ?_ step91170
  decide +kernel

theorem step154314 : Forces 13 101 11 [2,1,0,0,6,0,7,0,0,8,4,5] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step154315 : Forces 13 101 11 [2,1,10,0,6,0,7,0,0,8,4,5] [] Required := by
  refine priced 1 [(1,p 0x99084063182108)] ?_
  decide +kernel

theorem step235721 : Forces 13 101 12 [2,1,0,10,6,0,7,0,0,8,4,5] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step235722 : Forces 13 101 12 [2,1,11,10,6,0,7,0,0,8,4,5] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step235723 : Forces 13 101 12 [2,1,0,10,6,11,7,0,0,8,4,5] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step395451 : Forces 13 101 14 [2,1,0,10,6,0,7,11,0,8,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step395452 : Forces 13 101 14 [2,1,13,10,6,0,7,11,0,8,4,5] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step428855 : Forces 13 101 15 [2,1,0,10,6,13,7,11,0,8,4,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step428856 : Forces 13 101 15 [2,1,14,10,6,13,7,11,0,8,4,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step428857 : Forces 13 101 15 [2,1,0,10,6,13,7,11,14,8,4,5] [] Required := by
  refine collision 5 8 8 12 31 ?_
  decide +kernel

theorem step395453 : Forces 13 101 14 [2,1,0,10,6,13,7,11,0,8,4,5] [] Required := by
  refine splitGap ?_ step428855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step428856⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step428857⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step395454 : Forces 13 101 14 [2,1,0,10,6,0,7,11,13,8,4,5] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step331340 : Forces 13 101 13 [2,1,0,10,6,0,7,11,0,8,4,5] [] Required := by
  refine splitGap ?_ step395451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395452⟩, True.intro⟩, True.intro⟩, step395453⟩, True.intro⟩, True.intro⟩, step395454⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235724 : Forces 13 101 12 [2,1,0,10,6,0,7,11,0,8,4,5] [] Required := by
  refine advance 9 11 ?_ step331340
  decide +kernel

theorem step395455 : Forces 13 101 14 [2,1,0,10,6,0,7,0,11,8,4,5] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step395456 : Forces 13 101 14 [2,1,13,10,6,0,7,0,11,8,4,5] [] Required := by
  refine collision 2 4 8 11 23 ?_
  decide +kernel

theorem step395457 : Forces 13 101 14 [2,1,0,10,6,13,7,0,11,8,4,5] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step395458 : Forces 13 101 14 [2,1,0,10,6,0,7,13,11,8,4,5] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step331341 : Forces 13 101 13 [2,1,0,10,6,0,7,0,11,8,4,5] [] Required := by
  refine splitGap ?_ step395455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395456⟩, True.intro⟩, True.intro⟩, step395457⟩, True.intro⟩, step395458⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step235725 : Forces 13 101 12 [2,1,0,10,6,0,7,0,11,8,4,5] [] Required := by
  refine advance 9 11 ?_ step331341
  decide +kernel

theorem step154316 : Forces 13 101 11 [2,1,0,10,6,0,7,0,0,8,4,5] [] Required := by
  refine splitGap ?_ step235721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step235722⟩, True.intro⟩, True.intro⟩, step235723⟩, True.intro⟩, step235724⟩, step235725⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154317 : Forces 13 101 11 [2,1,0,0,6,10,7,0,0,8,4,5] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step154318 : Forces 13 101 11 [2,1,0,0,6,0,7,10,0,8,4,5] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step154319 : Forces 13 101 11 [2,1,0,0,6,0,7,0,10,8,4,5] [] Required := by
  refine priced 3 [(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step91171 : Forces 13 101 10 [2,1,0,0,6,0,7,0,0,8,4,5] [] Required := by
  refine splitGap ?_ step154314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154315⟩, step154316⟩, True.intro⟩, step154317⟩, True.intro⟩, step154318⟩, step154319⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44065 : Forces 13 101 9 [2,1,0,0,6,0,7,0,0,8,4,5] [] Required := by
  refine advance 10 12 ?_ step91171
  decide +kernel

theorem step19660 : Forces 13 101 8 [2,1,0,0,6,0,7,0,0,0,4,5] [] Required := by
  refine splitGap ?_ step44059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44060⟩, step44061⟩, True.intro⟩, step44062⟩, True.intro⟩, step44063⟩, step44064⟩, step44065⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
