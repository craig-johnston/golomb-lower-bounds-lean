import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step127835 : Forces 13 101 11 [1,3,0,0,0,0,5,0,7,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0xc92839344f2c518828c2),(1,p 0x99283913cd24418820c2),(1,p 0x990838f34b1c318818c2)] ?_
  decide +kernel

theorem step127836 : Forces 13 101 11 [1,3,10,0,0,0,5,0,7,9,6,2] [] Required := by
  refine priced 10001 [(1667,p 0x4c941c79e58841842082102),(1666,p 0x84207962108),(1667,p 0x294a)] ?_
  decide +kernel

theorem step202240 : Forces 13 101 12 [1,3,0,10,0,0,5,0,7,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step202241 : Forces 13 101 12 [1,3,11,10,0,0,5,0,7,9,6,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step292730 : Forces 13 101 13 [1,3,0,10,11,0,5,0,7,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step292731 : Forces 13 101 13 [1,3,12,10,11,0,5,0,7,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step292732 : Forces 13 101 13 [1,3,0,10,11,12,5,0,7,9,6,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step292733 : Forces 13 101 13 [1,3,0,10,11,0,5,12,7,9,6,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step202242 : Forces 13 101 12 [1,3,0,10,11,0,5,0,7,9,6,2] [] Required := by
  refine splitGap ?_ step292730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292731⟩, True.intro⟩, True.intro⟩, step292732⟩, True.intro⟩, step292733⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202243 : Forces 13 101 12 [1,3,0,10,0,11,5,0,7,9,6,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step202244 : Forces 13 101 12 [1,3,0,10,0,0,5,11,7,9,6,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step127837 : Forces 13 101 11 [1,3,0,10,0,0,5,0,7,9,6,2] [] Required := by
  refine splitGap ?_ step202240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202241⟩, True.intro⟩, step202242⟩, step202243⟩, True.intro⟩, step202244⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202245 : Forces 13 101 12 [1,3,0,0,10,0,5,0,7,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step202246 : Forces 13 101 12 [1,3,11,0,10,0,5,0,7,9,6,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step292734 : Forces 13 101 13 [1,3,0,11,10,0,5,0,7,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step292735 : Forces 13 101 13 [1,3,12,11,10,0,5,0,7,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step292736 : Forces 13 101 13 [1,3,0,11,10,12,5,0,7,9,6,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step292737 : Forces 13 101 13 [1,3,0,11,10,0,5,12,7,9,6,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step202247 : Forces 13 101 12 [1,3,0,11,10,0,5,0,7,9,6,2] [] Required := by
  refine splitGap ?_ step292734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292735⟩, True.intro⟩, True.intro⟩, step292736⟩, True.intro⟩, step292737⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202248 : Forces 13 101 12 [1,3,0,0,10,11,5,0,7,9,6,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step202249 : Forces 13 101 12 [1,3,0,0,10,0,5,11,7,9,6,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step127838 : Forces 13 101 11 [1,3,0,0,10,0,5,0,7,9,6,2] [] Required := by
  refine splitGap ?_ step202245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202246⟩, step202247⟩, True.intro⟩, step202248⟩, True.intro⟩, step202249⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127839 : Forces 13 101 11 [1,3,0,0,0,10,5,0,7,9,6,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step127840 : Forces 13 101 11 [1,3,0,0,0,0,5,10,7,9,6,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step70273 : Forces 13 101 10 [1,3,0,0,0,0,5,0,7,9,6,2] [] Required := by
  refine splitGap ?_ step127835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127836⟩, step127837⟩, step127838⟩, step127839⟩, True.intro⟩, step127840⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70274 : Forces 13 101 10 [1,3,0,0,0,0,5,0,0,7,6,2] [9] Required := by
  refine priced 18 [(1,p 0x32c92839344f2c518828c2),(1,p 0x3299283913cd24418820c2),(1,p 0x26990838f34b1c318818c2)] ?_
  decide +kernel

theorem step70275 : Forces 13 101 10 [1,3,9,0,0,0,5,0,0,7,6,2] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step127841 : Forces 13 101 11 [1,3,0,9,0,0,5,0,0,7,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step127842 : Forces 13 101 11 [1,3,10,9,0,0,5,0,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step202250 : Forces 13 101 12 [1,3,0,9,10,0,5,0,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step202251 : Forces 13 101 12 [1,3,11,9,10,0,5,0,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step292738 : Forces 13 101 13 [1,3,0,9,10,11,5,0,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step292739 : Forces 13 101 13 [1,3,12,9,10,11,5,0,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step415252 : Forces 13 101 15 [1,3,0,9,10,11,5,12,0,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step415253 : Forces 13 101 15 [1,3,14,9,10,11,5,12,0,7,6,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step415254 : Forces 13 101 15 [1,3,0,9,10,11,5,12,14,7,6,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step371370 : Forces 13 101 14 [1,3,0,9,10,11,5,12,0,7,6,2] [] Required := by
  refine splitGap ?_ step415252 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415253⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415254⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292740 : Forces 13 101 13 [1,3,0,9,10,11,5,12,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step371370
  decide +kernel

theorem step292741 : Forces 13 101 13 [1,3,0,9,10,11,5,0,12,7,6,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step202252 : Forces 13 101 12 [1,3,0,9,10,11,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step292738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292739⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292740⟩, step292741⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292742 : Forces 13 101 13 [1,3,0,9,10,0,5,11,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step292743 : Forces 13 101 13 [1,3,12,9,10,0,5,11,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step415255 : Forces 13 101 15 [1,3,0,9,10,12,5,11,0,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step415256 : Forces 13 101 15 [1,3,14,9,10,12,5,11,0,7,6,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step415257 : Forces 13 101 15 [1,3,0,9,10,12,5,11,14,7,6,2] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step371371 : Forces 13 101 14 [1,3,0,9,10,12,5,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step415255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415256⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415257⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292744 : Forces 13 101 13 [1,3,0,9,10,12,5,11,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step371371
  decide +kernel

theorem step292745 : Forces 13 101 13 [1,3,0,9,10,0,5,11,12,7,6,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step202253 : Forces 13 101 12 [1,3,0,9,10,0,5,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step292742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292743⟩, True.intro⟩, True.intro⟩, step292744⟩, True.intro⟩, True.intro⟩, step292745⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292746 : Forces 13 101 13 [1,3,0,9,10,0,5,0,11,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step292747 : Forces 13 101 13 [1,3,12,9,10,0,5,0,11,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step415258 : Forces 13 101 15 [1,3,0,9,10,12,5,0,11,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step415259 : Forces 13 101 15 [1,3,14,9,10,12,5,0,11,7,6,2] [] Required := by
  refine collision 1 4 8 12 26 ?_
  decide +kernel

theorem step415260 : Forces 13 101 15 [1,3,0,9,10,12,5,14,11,7,6,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step371372 : Forces 13 101 14 [1,3,0,9,10,12,5,0,11,7,6,2] [] Required := by
  refine splitGap ?_ step415258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415259⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415260⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292748 : Forces 13 101 13 [1,3,0,9,10,12,5,0,11,7,6,2] [] Required := by
  refine advance 9 11 ?_ step371372
  decide +kernel

theorem step415261 : Forces 13 101 15 [1,3,0,9,10,0,5,12,11,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step415262 : Forces 13 101 15 [1,3,14,9,10,0,5,12,11,7,6,2] [] Required := by
  refine collision 1 4 8 12 26 ?_
  decide +kernel

theorem step415263 : Forces 13 101 15 [1,3,0,9,10,14,5,12,11,7,6,2] [] Required := by
  refine collision 4 6 8 11 24 ?_
  decide +kernel

theorem step371373 : Forces 13 101 14 [1,3,0,9,10,0,5,12,11,7,6,2] [] Required := by
  refine splitGap ?_ step415261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415262⟩, True.intro⟩, True.intro⟩, step415263⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292749 : Forces 13 101 13 [1,3,0,9,10,0,5,12,11,7,6,2] [] Required := by
  refine advance 9 11 ?_ step371373
  decide +kernel

theorem step202254 : Forces 13 101 12 [1,3,0,9,10,0,5,0,11,7,6,2] [] Required := by
  refine splitGap ?_ step292746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292747⟩, True.intro⟩, True.intro⟩, step292748⟩, True.intro⟩, step292749⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127843 : Forces 13 101 11 [1,3,0,9,10,0,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step202250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202251⟩, True.intro⟩, True.intro⟩, step202252⟩, True.intro⟩, step202253⟩, step202254⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127844 : Forces 13 101 11 [1,3,0,9,0,10,5,0,0,7,6,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step127845 : Forces 13 101 11 [1,3,0,9,0,0,5,10,0,7,6,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step202255 : Forces 13 101 12 [1,3,0,9,0,0,5,0,10,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step202256 : Forces 13 101 12 [1,3,11,9,0,0,5,0,10,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step292750 : Forces 13 101 13 [1,3,0,9,11,0,5,0,10,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step292751 : Forces 13 101 13 [1,3,12,9,11,0,5,0,10,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step292752 : Forces 13 101 13 [1,3,0,9,11,12,5,0,10,7,6,2] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step292753 : Forces 13 101 13 [1,3,0,9,11,0,5,12,10,7,6,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step202257 : Forces 13 101 12 [1,3,0,9,11,0,5,0,10,7,6,2] [] Required := by
  refine splitGap ?_ step292750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292751⟩, True.intro⟩, True.intro⟩, step292752⟩, True.intro⟩, step292753⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292754 : Forces 13 101 13 [1,3,0,9,0,11,5,0,10,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step292755 : Forces 13 101 13 [1,3,12,9,0,11,5,0,10,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step292756 : Forces 13 101 13 [1,3,0,9,12,11,5,0,10,7,6,2] [] Required := by
  refine collision 4 6 8 11 23 ?_
  decide +kernel

theorem step292757 : Forces 13 101 13 [1,3,0,9,0,11,5,12,10,7,6,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step202258 : Forces 13 101 12 [1,3,0,9,0,11,5,0,10,7,6,2] [] Required := by
  refine splitGap ?_ step292754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292755⟩, True.intro⟩, step292756⟩, True.intro⟩, True.intro⟩, step292757⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202259 : Forces 13 101 12 [1,3,0,9,0,0,5,11,10,7,6,2] [] Required := by
  refine priced 10000 [(667,p 0x9a239482c518828c2),(666,p 0x89e314824418820c2)] ?_
  decide +kernel

theorem step127846 : Forces 13 101 11 [1,3,0,9,0,0,5,0,10,7,6,2] [] Required := by
  refine splitGap ?_ step202255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202256⟩, True.intro⟩, step202257⟩, step202258⟩, True.intro⟩, step202259⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70276 : Forces 13 101 10 [1,3,0,9,0,0,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step127841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127842⟩, True.intro⟩, step127843⟩, step127844⟩, True.intro⟩, step127845⟩, step127846⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127847 : Forces 13 101 11 [1,3,0,0,9,0,5,0,0,7,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step127848 : Forces 13 101 11 [1,3,10,0,9,0,5,0,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step202260 : Forces 13 101 12 [1,3,0,10,9,0,5,0,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step202261 : Forces 13 101 12 [1,3,11,10,9,0,5,0,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step292758 : Forces 13 101 13 [1,3,0,10,9,11,5,0,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step292759 : Forces 13 101 13 [1,3,12,10,9,11,5,0,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step415264 : Forces 13 101 15 [1,3,0,10,9,11,5,12,0,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step415265 : Forces 13 101 15 [1,3,14,10,9,11,5,12,0,7,6,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step450611 : Forces 13 101 19 [1,3,0,10,9,11,5,12,14,7,6,2] [18] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step450612 : Forces 13 101 19 [1,3,18,10,9,11,5,12,14,7,6,2] [] Required := by
  refine collision 1 3 8 10 21 ?_
  decide +kernel

theorem step449667 : Forces 13 101 18 [1,3,0,10,9,11,5,12,14,7,6,2] [] Required := by
  refine splitGap ?_ step450611 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450612⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step446044 : Forces 13 101 17 [1,3,0,10,9,11,5,12,14,7,6,2] [] Required := by
  refine advance 6 8 ?_ step449667
  decide +kernel

theorem step436880 : Forces 13 101 16 [1,3,0,10,9,11,5,12,14,7,6,2] [] Required := by
  refine advance 5 7 ?_ step446044
  decide +kernel

theorem step415266 : Forces 13 101 15 [1,3,0,10,9,11,5,12,14,7,6,2] [] Required := by
  refine advance 9 12 ?_ step436880
  decide +kernel

theorem step371374 : Forces 13 101 14 [1,3,0,10,9,11,5,12,0,7,6,2] [] Required := by
  refine splitGap ?_ step415264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415265⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415266⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292760 : Forces 13 101 13 [1,3,0,10,9,11,5,12,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step371374
  decide +kernel

theorem step292761 : Forces 13 101 13 [1,3,0,10,9,11,5,0,12,7,6,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step202262 : Forces 13 101 12 [1,3,0,10,9,11,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step292758 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292759⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292760⟩, step292761⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292762 : Forces 13 101 13 [1,3,0,10,9,0,5,11,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step292763 : Forces 13 101 13 [1,3,12,10,9,0,5,11,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step415267 : Forces 13 101 15 [1,3,0,10,9,12,5,11,0,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step415268 : Forces 13 101 15 [1,3,14,10,9,12,5,11,0,7,6,2] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step415269 : Forces 13 101 15 [1,3,0,10,9,12,5,11,14,7,6,2] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step371375 : Forces 13 101 14 [1,3,0,10,9,12,5,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step415267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415268⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415269⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292764 : Forces 13 101 13 [1,3,0,10,9,12,5,11,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step371375
  decide +kernel

theorem step292765 : Forces 13 101 13 [1,3,0,10,9,0,5,11,12,7,6,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step202263 : Forces 13 101 12 [1,3,0,10,9,0,5,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step292762 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292763⟩, True.intro⟩, True.intro⟩, step292764⟩, True.intro⟩, True.intro⟩, step292765⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292766 : Forces 13 101 13 [1,3,0,10,9,0,5,0,11,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step292767 : Forces 13 101 13 [1,3,12,10,9,0,5,0,11,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step292768 : Forces 13 101 13 [1,3,0,10,9,12,5,0,11,7,6,2] [] Required := by
  refine collision 4 7 8 12 26 ?_
  decide +kernel

theorem step415270 : Forces 13 101 15 [1,3,0,10,9,0,5,12,11,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step415271 : Forces 13 101 15 [1,3,14,10,9,0,5,12,11,7,6,2] [] Required := by
  refine collision 2 4 8 11 24 ?_
  decide +kernel

theorem step415272 : Forces 13 101 15 [1,3,0,10,9,14,5,12,11,7,6,2] [] Required := by
  refine collision 3 7 7 12 38 ?_
  decide +kernel

theorem step371376 : Forces 13 101 14 [1,3,0,10,9,0,5,12,11,7,6,2] [] Required := by
  refine splitGap ?_ step415270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415271⟩, True.intro⟩, True.intro⟩, step415272⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292769 : Forces 13 101 13 [1,3,0,10,9,0,5,12,11,7,6,2] [] Required := by
  refine advance 9 11 ?_ step371376
  decide +kernel

theorem step202264 : Forces 13 101 12 [1,3,0,10,9,0,5,0,11,7,6,2] [] Required := by
  refine splitGap ?_ step292766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292767⟩, True.intro⟩, True.intro⟩, step292768⟩, True.intro⟩, step292769⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127849 : Forces 13 101 11 [1,3,0,10,9,0,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step202260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202261⟩, True.intro⟩, True.intro⟩, step202262⟩, True.intro⟩, step202263⟩, step202264⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127850 : Forces 13 101 11 [1,3,0,0,9,10,5,0,0,7,6,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step127851 : Forces 13 101 11 [1,3,0,0,9,0,5,10,0,7,6,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step202265 : Forces 13 101 12 [1,3,0,0,9,0,5,0,10,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step202266 : Forces 13 101 12 [1,3,11,0,9,0,5,0,10,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step292770 : Forces 13 101 13 [1,3,0,11,9,0,5,0,10,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step292771 : Forces 13 101 13 [1,3,12,11,9,0,5,0,10,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step292772 : Forces 13 101 13 [1,3,0,11,9,12,5,0,10,7,6,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step292773 : Forces 13 101 13 [1,3,0,11,9,0,5,12,10,7,6,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step202267 : Forces 13 101 12 [1,3,0,11,9,0,5,0,10,7,6,2] [] Required := by
  refine splitGap ?_ step292770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292771⟩, True.intro⟩, True.intro⟩, step292772⟩, True.intro⟩, step292773⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202268 : Forces 13 101 12 [1,3,0,0,9,11,5,0,10,7,6,2] [] Required := by
  refine collision 4 7 8 12 25 ?_
  decide +kernel

theorem step202269 : Forces 13 101 12 [1,3,0,0,9,0,5,11,10,7,6,2] [] Required := by
  refine priced 9999 [(833,p 0x990628f2c518828c2),(834,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step127852 : Forces 13 101 11 [1,3,0,0,9,0,5,0,10,7,6,2] [] Required := by
  refine splitGap ?_ step202265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202266⟩, step202267⟩, True.intro⟩, step202268⟩, True.intro⟩, step202269⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70277 : Forces 13 101 10 [1,3,0,0,9,0,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step127847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127848⟩, step127849⟩, True.intro⟩, step127850⟩, True.intro⟩, step127851⟩, step127852⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127853 : Forces 13 101 11 [1,3,0,0,0,9,5,0,0,7,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c44f2c518828c2),(1,p 0x194c941c420c3cd24418820c2),(1,p 0x9a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step127854 : Forces 13 101 11 [1,3,10,0,0,9,5,0,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step202270 : Forces 13 101 12 [1,3,0,10,0,9,5,0,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step202271 : Forces 13 101 12 [1,3,11,10,0,9,5,0,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step292774 : Forces 13 101 13 [1,3,0,10,11,9,5,0,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step292775 : Forces 13 101 13 [1,3,12,10,11,9,5,0,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step446045 : Forces 13 101 17 [1,3,0,10,11,9,5,12,0,7,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step446046 : Forces 13 101 17 [1,3,16,10,11,9,5,12,0,7,6,2] [] Required := by
  refine collision 2 4 5 8 26 ?_
  decide +kernel

theorem step446047 : Forces 13 101 17 [1,3,0,10,11,9,5,12,16,7,6,2] [] Required := by
  refine collision 3 7 7 10 35 ?_
  decide +kernel

theorem step436881 : Forces 13 101 16 [1,3,0,10,11,9,5,12,0,7,6,2] [] Required := by
  refine splitGap ?_ step446045 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step446046⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446047⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step415273 : Forces 13 101 15 [1,3,0,10,11,9,5,12,0,7,6,2] [] Required := by
  refine advance 9 12 ?_ step436881
  decide +kernel

theorem step371377 : Forces 13 101 14 [1,3,0,10,11,9,5,12,0,7,6,2] [] Required := by
  refine advance 5 7 ?_ step415273
  decide +kernel

theorem step292776 : Forces 13 101 13 [1,3,0,10,11,9,5,12,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step371377
  decide +kernel

theorem step292777 : Forces 13 101 13 [1,3,0,10,11,9,5,0,12,7,6,2] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step202272 : Forces 13 101 12 [1,3,0,10,11,9,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step292774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292775⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292776⟩, step292777⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202273 : Forces 13 101 12 [1,3,0,10,0,9,5,11,0,7,6,2] [] Required := by
  refine priced 1 [(1,p 0x12948529418c6)] ?_
  decide +kernel

theorem step292778 : Forces 13 101 13 [1,3,0,10,0,9,5,0,11,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step292779 : Forces 13 101 13 [1,3,12,10,0,9,5,0,11,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step292780 : Forces 13 101 13 [1,3,0,10,12,9,5,0,11,7,6,2] [] Required := by
  refine collision 4 7 8 12 26 ?_
  decide +kernel

theorem step292781 : Forces 13 101 13 [1,3,0,10,0,9,5,12,11,7,6,2] [] Required := by
  refine collision 5 8 8 12 26 ?_
  decide +kernel

theorem step202274 : Forces 13 101 12 [1,3,0,10,0,9,5,0,11,7,6,2] [] Required := by
  refine splitGap ?_ step292778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292779⟩, True.intro⟩, step292780⟩, True.intro⟩, True.intro⟩, step292781⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127855 : Forces 13 101 11 [1,3,0,10,0,9,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step202270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202271⟩, True.intro⟩, step202272⟩, True.intro⟩, True.intro⟩, step202273⟩, step202274⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202275 : Forces 13 101 12 [1,3,0,0,10,9,5,0,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e250610828f2c518828c2),(1,p 0x653250710830d24418820c2),(1,p 0x26990838b1c318818c2)] ?_
  decide +kernel

theorem step202276 : Forces 13 101 12 [1,3,11,0,10,9,5,0,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step292782 : Forces 13 101 13 [1,3,0,11,10,9,5,0,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step292783 : Forces 13 101 13 [1,3,12,11,10,9,5,0,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step446048 : Forces 13 101 17 [1,3,0,11,10,9,5,12,0,7,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step446049 : Forces 13 101 17 [1,3,16,11,10,9,5,12,0,7,6,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step446050 : Forces 13 101 17 [1,3,0,11,10,9,5,12,16,7,6,2] [] Required := by
  refine collision 3 7 7 10 35 ?_
  decide +kernel

theorem step436882 : Forces 13 101 16 [1,3,0,11,10,9,5,12,0,7,6,2] [] Required := by
  refine splitGap ?_ step446048 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step446049⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446050⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step415274 : Forces 13 101 15 [1,3,0,11,10,9,5,12,0,7,6,2] [] Required := by
  refine advance 9 12 ?_ step436882
  decide +kernel

theorem step371378 : Forces 13 101 14 [1,3,0,11,10,9,5,12,0,7,6,2] [] Required := by
  refine advance 5 7 ?_ step415274
  decide +kernel

theorem step292784 : Forces 13 101 13 [1,3,0,11,10,9,5,12,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step371378
  decide +kernel

theorem step292785 : Forces 13 101 13 [1,3,0,11,10,9,5,0,12,7,6,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step202277 : Forces 13 101 12 [1,3,0,11,10,9,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step292782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292783⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step292784⟩, step292785⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202278 : Forces 13 101 12 [1,3,0,0,10,9,5,11,0,7,6,2] [] Required := by
  refine priced 10000 [(3333,p 0x1294891c318818c2),(6667,p 0x94a42108)] ?_
  decide +kernel

theorem step202279 : Forces 13 101 12 [1,3,0,0,10,9,5,0,11,7,6,2] [] Required := by
  refine collision 4 7 8 11 24 ?_
  decide +kernel

theorem step127856 : Forces 13 101 11 [1,3,0,0,10,9,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step202275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202276⟩, step202277⟩, True.intro⟩, True.intro⟩, True.intro⟩, step202278⟩, step202279⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127857 : Forces 13 101 11 [1,3,0,0,0,9,5,10,0,7,6,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step202280 : Forces 13 101 12 [1,3,0,0,0,9,5,0,10,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step202281 : Forces 13 101 12 [1,3,11,0,0,9,5,0,10,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step292786 : Forces 13 101 13 [1,3,0,11,0,9,5,0,10,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step292787 : Forces 13 101 13 [1,3,12,11,0,9,5,0,10,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step292788 : Forces 13 101 13 [1,3,0,11,12,9,5,0,10,7,6,2] [] Required := by
  refine collision 3 5 8 11 23 ?_
  decide +kernel

theorem step292789 : Forces 13 101 13 [1,3,0,11,0,9,5,12,10,7,6,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step202282 : Forces 13 101 12 [1,3,0,11,0,9,5,0,10,7,6,2] [] Required := by
  refine splitGap ?_ step292786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292787⟩, True.intro⟩, step292788⟩, True.intro⟩, True.intro⟩, step292789⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202283 : Forces 13 101 12 [1,3,0,0,11,9,5,0,10,7,6,2] [] Required := by
  refine collision 4 7 8 12 25 ?_
  decide +kernel

theorem step202284 : Forces 13 101 12 [1,3,0,0,0,9,5,11,10,7,6,2] [] Required := by
  refine collision 5 8 8 12 25 ?_
  decide +kernel

theorem step127858 : Forces 13 101 11 [1,3,0,0,0,9,5,0,10,7,6,2] [] Required := by
  refine splitGap ?_ step202280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202281⟩, step202282⟩, step202283⟩, True.intro⟩, True.intro⟩, step202284⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70278 : Forces 13 101 10 [1,3,0,0,0,9,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step127853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127854⟩, step127855⟩, step127856⟩, True.intro⟩, True.intro⟩, step127857⟩, step127858⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127859 : Forces 13 101 11 [1,3,0,0,0,0,5,9,0,7,6,2] [10] Required := by
  refine priced 18 [(1,p 0x19312812939344f2c518828c2),(1,p 0x1925281293913cd24418820c2),(1,p 0x992940f34b1c318818c2)] ?_
  decide +kernel

theorem step127860 : Forces 13 101 11 [1,3,10,0,0,0,5,9,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step202285 : Forces 13 101 12 [1,3,0,10,0,0,5,9,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step202286 : Forces 13 101 12 [1,3,11,10,0,0,5,9,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step292790 : Forces 13 101 13 [1,3,0,10,11,0,5,9,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step292791 : Forces 13 101 13 [1,3,12,10,11,0,5,9,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step446051 : Forces 13 101 17 [1,3,0,10,11,12,5,9,0,7,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step446052 : Forces 13 101 17 [1,3,16,10,11,12,5,9,0,7,6,2] [] Required := by
  refine collision 2 4 5 8 26 ?_
  decide +kernel

theorem step446053 : Forces 13 101 17 [1,3,0,10,11,12,5,9,16,7,6,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step436883 : Forces 13 101 16 [1,3,0,10,11,12,5,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step446051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step446052⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446053⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step415275 : Forces 13 101 15 [1,3,0,10,11,12,5,9,0,7,6,2] [] Required := by
  refine advance 9 12 ?_ step436883
  decide +kernel

theorem step371379 : Forces 13 101 14 [1,3,0,10,11,12,5,9,0,7,6,2] [] Required := by
  refine advance 6 8 ?_ step415275
  decide +kernel

theorem step292792 : Forces 13 101 13 [1,3,0,10,11,12,5,9,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step371379
  decide +kernel

theorem step292793 : Forces 13 101 13 [1,3,0,10,11,0,5,9,12,7,6,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step202287 : Forces 13 101 12 [1,3,0,10,11,0,5,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step292790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292791⟩, True.intro⟩, True.intro⟩, step292792⟩, True.intro⟩, True.intro⟩, step292793⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202288 : Forces 13 101 12 [1,3,0,10,0,11,5,9,0,7,6,2] [] Required := by
  refine priced 1 [(1,p 0x12948529418c6)] ?_
  decide +kernel

theorem step202289 : Forces 13 101 12 [1,3,0,10,0,0,5,9,11,7,6,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step127861 : Forces 13 101 11 [1,3,0,10,0,0,5,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step202285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202286⟩, True.intro⟩, step202287⟩, step202288⟩, True.intro⟩, True.intro⟩, step202289⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202290 : Forces 13 101 12 [1,3,0,0,10,0,5,9,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step202291 : Forces 13 101 12 [1,3,11,0,10,0,5,9,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step292794 : Forces 13 101 13 [1,3,0,11,10,0,5,9,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step292795 : Forces 13 101 13 [1,3,12,11,10,0,5,9,0,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step446054 : Forces 13 101 17 [1,3,0,11,10,12,5,9,0,7,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step446055 : Forces 13 101 17 [1,3,16,11,10,12,5,9,0,7,6,2] [] Required := by
  refine collision 2 4 4 7 27 ?_
  decide +kernel

theorem step446056 : Forces 13 101 17 [1,3,0,11,10,12,5,9,16,7,6,2] [] Required := by
  refine collision 3 7 7 11 38 ?_
  decide +kernel

theorem step436884 : Forces 13 101 16 [1,3,0,11,10,12,5,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step446054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step446055⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446056⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step415276 : Forces 13 101 15 [1,3,0,11,10,12,5,9,0,7,6,2] [] Required := by
  refine advance 9 12 ?_ step436884
  decide +kernel

theorem step371380 : Forces 13 101 14 [1,3,0,11,10,12,5,9,0,7,6,2] [] Required := by
  refine advance 6 8 ?_ step415276
  decide +kernel

theorem step292796 : Forces 13 101 13 [1,3,0,11,10,12,5,9,0,7,6,2] [] Required := by
  refine advance 9 11 ?_ step371380
  decide +kernel

theorem step292797 : Forces 13 101 13 [1,3,0,11,10,0,5,9,12,7,6,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step202292 : Forces 13 101 12 [1,3,0,11,10,0,5,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step292794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292795⟩, True.intro⟩, True.intro⟩, step292796⟩, True.intro⟩, True.intro⟩, step292797⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202293 : Forces 13 101 12 [1,3,0,0,10,11,5,9,0,7,6,2] [] Required := by
  refine priced 1 [(1,p 0x25291218c6)] ?_
  decide +kernel

theorem step202294 : Forces 13 101 12 [1,3,0,0,10,0,5,9,11,7,6,2] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step127862 : Forces 13 101 11 [1,3,0,0,10,0,5,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step202290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202291⟩, step202292⟩, True.intro⟩, step202293⟩, True.intro⟩, True.intro⟩, step202294⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127863 : Forces 13 101 11 [1,3,0,0,0,10,5,9,0,7,6,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step127864 : Forces 13 101 11 [1,3,0,0,0,0,5,9,10,7,6,2] [] Required := by
  refine priced 18 [(1,p 0x1344f2c518828c2),(1,p 0x113cd24418820c2),(1,p 0xf34b1c318818c2)] ?_
  decide +kernel

theorem step70279 : Forces 13 101 10 [1,3,0,0,0,0,5,9,0,7,6,2] [] Required := by
  refine splitGap ?_ step127859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127860⟩, step127861⟩, step127862⟩, step127863⟩, True.intro⟩, True.intro⟩, step127864⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127865 : Forces 13 101 11 [1,3,0,0,0,0,5,0,9,7,6,2] [10] Required := by
  refine priced 18 [(1,p 0xc92839344f2c518828c2),(1,p 0x99283913cd24418820c2),(1,p 0x990838f34b1c318818c2)] ?_
  decide +kernel

theorem step127866 : Forces 13 101 11 [1,3,10,0,0,0,5,0,9,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step202295 : Forces 13 101 12 [1,3,0,10,0,0,5,0,9,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step202296 : Forces 13 101 12 [1,3,11,10,0,0,5,0,9,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step292798 : Forces 13 101 13 [1,3,0,10,11,0,5,0,9,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step292799 : Forces 13 101 13 [1,3,12,10,11,0,5,0,9,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step415277 : Forces 13 101 15 [1,3,0,10,11,12,5,0,9,7,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step415278 : Forces 13 101 15 [1,3,14,10,11,12,5,0,9,7,6,2] [] Required := by
  refine collision 2 4 8 12 24 ?_
  decide +kernel

theorem step415279 : Forces 13 101 15 [1,3,0,10,11,12,5,14,9,7,6,2] [] Required := by
  refine collision 3 7 7 12 38 ?_
  decide +kernel

theorem step371381 : Forces 13 101 14 [1,3,0,10,11,12,5,0,9,7,6,2] [] Required := by
  refine splitGap ?_ step415277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415278⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415279⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step292800 : Forces 13 101 13 [1,3,0,10,11,12,5,0,9,7,6,2] [] Required := by
  refine advance 9 11 ?_ step371381
  decide +kernel

theorem step292801 : Forces 13 101 13 [1,3,0,10,11,0,5,12,9,7,6,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step202297 : Forces 13 101 12 [1,3,0,10,11,0,5,0,9,7,6,2] [] Required := by
  refine splitGap ?_ step292798 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292799⟩, True.intro⟩, True.intro⟩, step292800⟩, True.intro⟩, step292801⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202298 : Forces 13 101 12 [1,3,0,10,0,11,5,0,9,7,6,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step202299 : Forces 13 101 12 [1,3,0,10,0,0,5,11,9,7,6,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step127867 : Forces 13 101 11 [1,3,0,10,0,0,5,0,9,7,6,2] [] Required := by
  refine splitGap ?_ step202295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202296⟩, True.intro⟩, step202297⟩, step202298⟩, True.intro⟩, step202299⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202300 : Forces 13 101 12 [1,3,0,0,10,0,5,0,9,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step202301 : Forces 13 101 12 [1,3,11,0,10,0,5,0,9,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step292802 : Forces 13 101 13 [1,3,0,11,10,0,5,0,9,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step292803 : Forces 13 101 13 [1,3,12,11,10,0,5,0,9,7,6,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step292804 : Forces 13 101 13 [1,3,0,11,10,12,5,0,9,7,6,2] [] Required := by
  refine collision 4 6 8 11 22 ?_
  decide +kernel

theorem step292805 : Forces 13 101 13 [1,3,0,11,10,0,5,12,9,7,6,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step202302 : Forces 13 101 12 [1,3,0,11,10,0,5,0,9,7,6,2] [] Required := by
  refine splitGap ?_ step292802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step292803⟩, True.intro⟩, True.intro⟩, step292804⟩, True.intro⟩, step292805⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202303 : Forces 13 101 12 [1,3,0,0,10,11,5,0,9,7,6,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step202304 : Forces 13 101 12 [1,3,0,0,10,0,5,11,9,7,6,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step127868 : Forces 13 101 11 [1,3,0,0,10,0,5,0,9,7,6,2] [] Required := by
  refine splitGap ?_ step202300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step202301⟩, step202302⟩, True.intro⟩, step202303⟩, True.intro⟩, step202304⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step127869 : Forces 13 101 11 [1,3,0,0,0,10,5,0,9,7,6,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step127870 : Forces 13 101 11 [1,3,0,0,0,0,5,10,9,7,6,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step70280 : Forces 13 101 10 [1,3,0,0,0,0,5,0,9,7,6,2] [] Required := by
  refine splitGap ?_ step127865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127866⟩, step127867⟩, step127868⟩, step127869⟩, True.intro⟩, step127870⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32775 : Forces 13 101 9 [1,3,0,0,0,0,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step70274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70275⟩, step70276⟩, step70277⟩, step70278⟩, True.intro⟩, step70279⟩, step70280⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14570 : Forces 13 101 8 [1,3,0,0,0,0,5,0,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step32775
  decide +kernel

theorem step6813 : Forces 13 101 7 [1,3,0,0,0,0,0,5,0,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x32cb262504d344f2c518828c2),(1,p 0x32cb24a504d13cd24418820c2),(1,p 0x32ca64a5044f34b1c318818c2)] ?_
  decide +kernel

end Pure13L101
