import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step33042 : Forces 13 101 9 [1,3,0,0,0,0,7,5,0,6,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312812939344f2c518828c2),(1,p 0xc98b51925281293913cd24418820c2),(1,p 0x64c5a8992940f34b1c318818c2)] ?_
  decide +kernel

theorem step33043 : Forces 13 101 9 [1,3,8,0,0,0,7,5,0,6,0,2] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step70911 : Forces 13 101 10 [1,3,0,8,0,0,7,5,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step70912 : Forces 13 101 10 [1,3,9,8,0,0,7,5,0,6,0,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step128694 : Forces 13 101 11 [1,3,0,8,9,0,7,5,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step128695 : Forces 13 101 11 [1,3,10,8,9,0,7,5,0,6,0,2] [] Required := by
  refine priced 10001 [(1429,p 0x19316a2a5250252722398a),(714,p 0xc98b51525281e318a),(714,p 0x18b5894a4318c)] ?_
  decide +kernel

theorem step128696 : Forces 13 101 11 [1,3,0,8,9,10,7,5,0,6,0,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step128697 : Forces 13 101 11 [1,3,0,8,9,0,7,5,10,6,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831439882c518828c2),(1,p 0x64c5a862d2447314318824418820c2),(1,p 0x19316a1e318a1c318818c2)] ?_
  decide +kernel

theorem step128698 : Forces 13 101 11 [1,3,0,8,9,0,7,5,0,6,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step70913 : Forces 13 101 10 [1,3,0,8,9,0,7,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step128694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128695⟩, True.intro⟩, True.intro⟩, step128696⟩, True.intro⟩, True.intro⟩, step128697⟩, True.intro⟩, step128698⟩, True.intro⟩
  decide +kernel

theorem step128699 : Forces 13 101 11 [1,3,0,8,0,9,7,5,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step128700 : Forces 13 101 11 [1,3,10,8,0,9,7,5,0,6,0,2] [] Required := by
  refine collision 1 4 5 8 21 ?_
  decide +kernel

theorem step203092 : Forces 13 101 12 [1,3,0,8,10,9,7,5,0,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step203093 : Forces 13 101 12 [1,3,11,8,10,9,7,5,0,6,0,2] [] Required := by
  refine collision 2 4 4 6 19 ?_
  decide +kernel

theorem step203094 : Forces 13 101 12 [1,3,0,8,10,9,7,5,11,6,0,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step203095 : Forces 13 101 12 [1,3,0,8,10,9,7,5,0,6,11,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step128701 : Forces 13 101 11 [1,3,0,8,10,9,7,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step203092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203093⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step203094⟩, True.intro⟩, step203095⟩, True.intro⟩
  decide +kernel

theorem step128702 : Forces 13 101 11 [1,3,0,8,0,9,7,5,10,6,0,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step128703 : Forces 13 101 11 [1,3,0,8,0,9,7,5,0,6,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step70914 : Forces 13 101 10 [1,3,0,8,0,9,7,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step128699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128700⟩, True.intro⟩, step128701⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128702⟩, True.intro⟩, step128703⟩, True.intro⟩
  decide +kernel

theorem step70915 : Forces 13 101 10 [1,3,0,8,0,0,7,5,9,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step128704 : Forces 13 101 11 [1,3,0,8,0,0,7,5,0,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step128705 : Forces 13 101 11 [1,3,10,8,0,0,7,5,0,6,9,2] [] Required := by
  refine priced 4 [(1,p 0x992940949c89a2948),(1,p 0x94a4294a)] ?_
  decide +kernel

theorem step372211 : Forces 13 101 14 [1,3,0,8,10,0,7,5,0,6,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step372212 : Forces 13 101 14 [1,3,13,8,10,0,7,5,0,6,9,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step415676 : Forces 13 101 15 [1,3,0,8,10,13,7,5,0,6,9,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step415677 : Forces 13 101 15 [1,3,14,8,10,13,7,5,0,6,9,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step415678 : Forces 13 101 15 [1,3,0,8,10,13,7,5,14,6,9,2] [] Required := by
  refine collision 3 6 8 12 31 ?_
  decide +kernel

theorem step372213 : Forces 13 101 14 [1,3,0,8,10,13,7,5,0,6,9,2] [] Required := by
  refine splitGap ?_ step415676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415677⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415678⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372214 : Forces 13 101 14 [1,3,0,8,10,0,7,5,13,6,9,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step293829 : Forces 13 101 13 [1,3,0,8,10,0,7,5,0,6,9,2] [] Required := by
  refine splitGap ?_ step372211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372212⟩, True.intro⟩, True.intro⟩, step372213⟩, True.intro⟩, True.intro⟩, step372214⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203096 : Forces 13 101 12 [1,3,0,8,10,0,7,5,0,6,9,2] [] Required := by
  refine advance 6 8 ?_ step293829
  decide +kernel

theorem step128706 : Forces 13 101 11 [1,3,0,8,10,0,7,5,0,6,9,2] [] Required := by
  refine advance 10 12 ?_ step203096
  decide +kernel

theorem step128707 : Forces 13 101 11 [1,3,0,8,0,10,7,5,0,6,9,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step128708 : Forces 13 101 11 [1,3,0,8,0,0,7,5,10,6,9,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step70916 : Forces 13 101 10 [1,3,0,8,0,0,7,5,0,6,9,2] [] Required := by
  refine splitGap ?_ step128704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128705⟩, True.intro⟩, step128706⟩, step128707⟩, True.intro⟩, True.intro⟩, step128708⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33044 : Forces 13 101 9 [1,3,0,8,0,0,7,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step70911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70912⟩, True.intro⟩, step70913⟩, step70914⟩, True.intro⟩, True.intro⟩, step70915⟩, True.intro⟩, step70916⟩, True.intro⟩
  decide +kernel

theorem step70917 : Forces 13 101 10 [1,3,0,0,8,0,7,5,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step70918 : Forces 13 101 10 [1,3,9,0,8,0,7,5,0,6,0,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step128709 : Forces 13 101 11 [1,3,0,9,8,0,7,5,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step128710 : Forces 13 101 11 [1,3,10,9,8,0,7,5,0,6,0,2] [] Required := by
  refine priced 10001 [(1429,p 0x19316a2a5250252722398a),(714,p 0xc98b51525281e318a),(714,p 0x18b5894a4318c)] ?_
  decide +kernel

theorem step128711 : Forces 13 101 11 [1,3,0,9,8,10,7,5,0,6,0,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step128712 : Forces 13 101 11 [1,3,0,9,8,0,7,5,10,6,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831439882c518828c2),(1,p 0x64c5a862d2447314318824418820c2),(1,p 0x19316a1e318a1c318818c2)] ?_
  decide +kernel

theorem step128713 : Forces 13 101 11 [1,3,0,9,8,0,7,5,0,6,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step70919 : Forces 13 101 10 [1,3,0,9,8,0,7,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step128709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128710⟩, True.intro⟩, True.intro⟩, step128711⟩, True.intro⟩, True.intro⟩, step128712⟩, True.intro⟩, step128713⟩, True.intro⟩
  decide +kernel

theorem step128714 : Forces 13 101 11 [1,3,0,0,8,9,7,5,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a326250252712930f2c518828c2),(1,p 0xc98b519252812938d24418820c2),(1,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step128715 : Forces 13 101 11 [1,3,10,0,8,9,7,5,0,6,0,2] [] Required := by
  refine priced 8 [(1,p 0x64c5a8a94940949c58841842082102),(1,p 0xc98b5152528162106)] ?_
  decide +kernel

theorem step203097 : Forces 13 101 12 [1,3,0,10,8,9,7,5,0,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step203098 : Forces 13 101 12 [1,3,11,10,8,9,7,5,0,6,0,2] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step203099 : Forces 13 101 12 [1,3,0,10,8,9,7,5,11,6,0,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step203100 : Forces 13 101 12 [1,3,0,10,8,9,7,5,0,6,11,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step128716 : Forces 13 101 11 [1,3,0,10,8,9,7,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step203097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203098⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step203099⟩, True.intro⟩, step203100⟩, True.intro⟩
  decide +kernel

theorem step128717 : Forces 13 101 11 [1,3,0,0,8,9,7,5,10,6,0,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step128718 : Forces 13 101 11 [1,3,0,0,8,9,7,5,0,6,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step70920 : Forces 13 101 10 [1,3,0,0,8,9,7,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step128714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128715⟩, step128716⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128717⟩, True.intro⟩, step128718⟩, True.intro⟩
  decide +kernel

theorem step70921 : Forces 13 101 10 [1,3,0,0,8,0,7,5,9,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step128719 : Forces 13 101 11 [1,3,0,0,8,0,7,5,0,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step128720 : Forces 13 101 11 [1,3,10,0,8,0,7,5,0,6,9,2] [] Required := by
  refine priced 10001 [(1429,p 0xa9294073182908),(1428,p 0x1294873182908),(4286,p 0x1294863182108)] ?_
  decide +kernel

theorem step372215 : Forces 13 101 14 [1,3,0,10,8,0,7,5,0,6,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step372216 : Forces 13 101 14 [1,3,13,10,8,0,7,5,0,6,9,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step415679 : Forces 13 101 15 [1,3,0,10,8,13,7,5,0,6,9,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step415680 : Forces 13 101 15 [1,3,14,10,8,13,7,5,0,6,9,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step415681 : Forces 13 101 15 [1,3,0,10,8,13,7,5,14,6,9,2] [] Required := by
  refine collision 3 6 8 12 31 ?_
  decide +kernel

theorem step372217 : Forces 13 101 14 [1,3,0,10,8,13,7,5,0,6,9,2] [] Required := by
  refine splitGap ?_ step415679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415680⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415681⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372218 : Forces 13 101 14 [1,3,0,10,8,0,7,5,13,6,9,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step293830 : Forces 13 101 13 [1,3,0,10,8,0,7,5,0,6,9,2] [] Required := by
  refine splitGap ?_ step372215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372216⟩, True.intro⟩, True.intro⟩, step372217⟩, True.intro⟩, True.intro⟩, step372218⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203101 : Forces 13 101 12 [1,3,0,10,8,0,7,5,0,6,9,2] [] Required := by
  refine advance 6 8 ?_ step293830
  decide +kernel

theorem step128721 : Forces 13 101 11 [1,3,0,10,8,0,7,5,0,6,9,2] [] Required := by
  refine advance 10 12 ?_ step203101
  decide +kernel

theorem step128722 : Forces 13 101 11 [1,3,0,0,8,10,7,5,0,6,9,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step128723 : Forces 13 101 11 [1,3,0,0,8,0,7,5,10,6,9,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step70922 : Forces 13 101 10 [1,3,0,0,8,0,7,5,0,6,9,2] [] Required := by
  refine splitGap ?_ step128719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128720⟩, step128721⟩, True.intro⟩, step128722⟩, True.intro⟩, True.intro⟩, step128723⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33045 : Forces 13 101 9 [1,3,0,0,8,0,7,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step70917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70918⟩, step70919⟩, True.intro⟩, step70920⟩, True.intro⟩, True.intro⟩, step70921⟩, True.intro⟩, step70922⟩, True.intro⟩
  decide +kernel

theorem step70923 : Forces 13 101 10 [1,3,0,0,0,8,7,5,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step70924 : Forces 13 101 10 [1,3,9,0,0,8,7,5,0,6,0,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step128724 : Forces 13 101 11 [1,3,0,9,0,8,7,5,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step128725 : Forces 13 101 11 [1,3,10,9,0,8,7,5,0,6,0,2] [] Required := by
  refine priced 10000 [(357,p 0x19316a32625029271493111ca40c51862883142),(714,p 0x19316a2a525025271a2948),(1072,p 0xc98b51325281a2948)] ?_
  decide +kernel

theorem step203102 : Forces 13 101 12 [1,3,0,9,10,8,7,5,0,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step203103 : Forces 13 101 12 [1,3,11,9,10,8,7,5,0,6,0,2] [] Required := by
  refine collision 2 4 5 8 20 ?_
  decide +kernel

theorem step203104 : Forces 13 101 12 [1,3,0,9,10,8,7,5,11,6,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d02c518828c2),(1,p 0x64c5a862d224418820c2),(1,p 0x3262d41c318818c2)] ?_
  decide +kernel

theorem step203105 : Forces 13 101 12 [1,3,0,9,10,8,7,5,0,6,11,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step128726 : Forces 13 101 11 [1,3,0,9,10,8,7,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step203102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203103⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step203104⟩, True.intro⟩, step203105⟩, True.intro⟩
  decide +kernel

theorem step128727 : Forces 13 101 11 [1,3,0,9,0,8,7,5,10,6,0,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step128728 : Forces 13 101 11 [1,3,0,9,0,8,7,5,0,6,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step70925 : Forces 13 101 10 [1,3,0,9,0,8,7,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step128724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128725⟩, True.intro⟩, step128726⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128727⟩, True.intro⟩, step128728⟩, True.intro⟩
  decide +kernel

theorem step128729 : Forces 13 101 11 [1,3,0,0,9,8,7,5,0,6,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a326250252712930f2c518828c2),(1,p 0xc98b519252812938d24418820c2),(1,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step128730 : Forces 13 101 11 [1,3,10,0,9,8,7,5,0,6,0,2] [] Required := by
  refine priced 8 [(1,p 0x64c5a8a94940949c58841842082102),(1,p 0xc98b5152528162106)] ?_
  decide +kernel

theorem step203106 : Forces 13 101 12 [1,3,0,10,9,8,7,5,0,6,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step203107 : Forces 13 101 12 [1,3,11,10,9,8,7,5,0,6,0,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step203108 : Forces 13 101 12 [1,3,0,10,9,8,7,5,11,6,0,2] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step203109 : Forces 13 101 12 [1,3,0,10,9,8,7,5,0,6,11,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step128731 : Forces 13 101 11 [1,3,0,10,9,8,7,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step203106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203107⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step203108⟩, True.intro⟩, step203109⟩, True.intro⟩
  decide +kernel

theorem step128732 : Forces 13 101 11 [1,3,0,0,9,8,7,5,10,6,0,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step128733 : Forces 13 101 11 [1,3,0,0,9,8,7,5,0,6,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step70926 : Forces 13 101 10 [1,3,0,0,9,8,7,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step128729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128730⟩, step128731⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128732⟩, True.intro⟩, step128733⟩, True.intro⟩
  decide +kernel

theorem step70927 : Forces 13 101 10 [1,3,0,0,0,8,7,5,9,6,0,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step70928 : Forces 13 101 10 [1,3,0,0,0,8,7,5,0,6,9,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step33046 : Forces 13 101 9 [1,3,0,0,0,8,7,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step70923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70924⟩, step70925⟩, step70926⟩, True.intro⟩, True.intro⟩, True.intro⟩, step70927⟩, True.intro⟩, step70928⟩, True.intro⟩
  decide +kernel

theorem step33047 : Forces 13 101 9 [1,3,0,0,0,0,7,5,8,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41344f2c518828c2),(1,p 0x19316a18b4913cd24418820c2),(1,p 0xc98b50f34b1c318818c2)] ?_
  decide +kernel

theorem step70929 : Forces 13 101 10 [1,3,0,0,0,0,7,5,0,6,8,2] [9] Required := by
  refine priced 18 [(1,p 0x19312812939344f2c518828c2),(1,p 0x1925281293913cd24418820c2),(1,p 0x992940f34b1c318818c2)] ?_
  decide +kernel

theorem step70930 : Forces 13 101 10 [1,3,9,0,0,0,7,5,0,6,8,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step203110 : Forces 13 101 12 [1,3,0,9,0,0,7,5,0,6,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step203111 : Forces 13 101 12 [1,3,11,9,0,0,7,5,0,6,8,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step372219 : Forces 13 101 14 [1,3,0,9,11,0,7,5,0,6,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step372220 : Forces 13 101 14 [1,3,13,9,11,0,7,5,0,6,8,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step372221 : Forces 13 101 14 [1,3,0,9,11,13,7,5,0,6,8,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step372222 : Forces 13 101 14 [1,3,0,9,11,0,7,5,13,6,8,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step293831 : Forces 13 101 13 [1,3,0,9,11,0,7,5,0,6,8,2] [] Required := by
  refine splitGap ?_ step372219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372220⟩, True.intro⟩, True.intro⟩, step372221⟩, True.intro⟩, True.intro⟩, step372222⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203112 : Forces 13 101 12 [1,3,0,9,11,0,7,5,0,6,8,2] [] Required := by
  refine advance 6 8 ?_ step293831
  decide +kernel

theorem step372223 : Forces 13 101 14 [1,3,0,9,0,11,7,5,0,6,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step372224 : Forces 13 101 14 [1,3,13,9,0,11,7,5,0,6,8,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step436998 : Forces 13 101 16 [1,3,0,9,13,11,7,5,0,6,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step436999 : Forces 13 101 16 [1,3,15,9,13,11,7,5,0,6,8,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step437000 : Forces 13 101 16 [1,3,0,9,13,11,7,5,15,6,8,2] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step415682 : Forces 13 101 15 [1,3,0,9,13,11,7,5,0,6,8,2] [] Required := by
  refine splitGap ?_ step436998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436999⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437000⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372225 : Forces 13 101 14 [1,3,0,9,13,11,7,5,0,6,8,2] [] Required := by
  refine advance 9 11 ?_ step415682
  decide +kernel

theorem step372226 : Forces 13 101 14 [1,3,0,9,0,11,7,5,13,6,8,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step293832 : Forces 13 101 13 [1,3,0,9,0,11,7,5,0,6,8,2] [] Required := by
  refine splitGap ?_ step372223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372224⟩, True.intro⟩, step372225⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372226⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203113 : Forces 13 101 12 [1,3,0,9,0,11,7,5,0,6,8,2] [] Required := by
  refine advance 6 8 ?_ step293832
  decide +kernel

theorem step203114 : Forces 13 101 12 [1,3,0,9,0,0,7,5,11,6,8,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step128734 : Forces 13 101 11 [1,3,0,9,0,0,7,5,0,6,8,2] [] Required := by
  refine splitGap ?_ step203110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203111⟩, True.intro⟩, step203112⟩, step203113⟩, True.intro⟩, True.intro⟩, step203114⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70931 : Forces 13 101 10 [1,3,0,9,0,0,7,5,0,6,8,2] [] Required := by
  refine advance 10 12 ?_ step128734
  decide +kernel

theorem step203115 : Forces 13 101 12 [1,3,0,0,9,0,7,5,0,6,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step203116 : Forces 13 101 12 [1,3,11,0,9,0,7,5,0,6,8,2] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step372227 : Forces 13 101 14 [1,3,0,11,9,0,7,5,0,6,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step372228 : Forces 13 101 14 [1,3,13,11,9,0,7,5,0,6,8,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step372229 : Forces 13 101 14 [1,3,0,11,9,13,7,5,0,6,8,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step372230 : Forces 13 101 14 [1,3,0,11,9,0,7,5,13,6,8,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step293833 : Forces 13 101 13 [1,3,0,11,9,0,7,5,0,6,8,2] [] Required := by
  refine splitGap ?_ step372227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372228⟩, True.intro⟩, True.intro⟩, step372229⟩, True.intro⟩, True.intro⟩, step372230⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203117 : Forces 13 101 12 [1,3,0,11,9,0,7,5,0,6,8,2] [] Required := by
  refine advance 6 8 ?_ step293833
  decide +kernel

theorem step372231 : Forces 13 101 14 [1,3,0,0,9,11,7,5,0,6,8,2] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step372232 : Forces 13 101 14 [1,3,13,0,9,11,7,5,0,6,8,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step437001 : Forces 13 101 16 [1,3,0,13,9,11,7,5,0,6,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step437002 : Forces 13 101 16 [1,3,15,13,9,11,7,5,0,6,8,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step437003 : Forces 13 101 16 [1,3,0,13,9,11,7,5,15,6,8,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step415683 : Forces 13 101 15 [1,3,0,13,9,11,7,5,0,6,8,2] [] Required := by
  refine splitGap ?_ step437001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step437002⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step437003⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372233 : Forces 13 101 14 [1,3,0,13,9,11,7,5,0,6,8,2] [] Required := by
  refine advance 9 11 ?_ step415683
  decide +kernel

theorem step372234 : Forces 13 101 14 [1,3,0,0,9,11,7,5,13,6,8,2] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step293834 : Forces 13 101 13 [1,3,0,0,9,11,7,5,0,6,8,2] [] Required := by
  refine splitGap ?_ step372231 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372232⟩, step372233⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372234⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203118 : Forces 13 101 12 [1,3,0,0,9,11,7,5,0,6,8,2] [] Required := by
  refine advance 6 8 ?_ step293834
  decide +kernel

theorem step203119 : Forces 13 101 12 [1,3,0,0,9,0,7,5,11,6,8,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step128735 : Forces 13 101 11 [1,3,0,0,9,0,7,5,0,6,8,2] [] Required := by
  refine splitGap ?_ step203115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203116⟩, step203117⟩, True.intro⟩, step203118⟩, True.intro⟩, True.intro⟩, step203119⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70932 : Forces 13 101 10 [1,3,0,0,9,0,7,5,0,6,8,2] [] Required := by
  refine advance 10 12 ?_ step128735
  decide +kernel

theorem step70933 : Forces 13 101 10 [1,3,0,0,0,9,7,5,0,6,8,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step70934 : Forces 13 101 10 [1,3,0,0,0,0,7,5,9,6,8,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step33048 : Forces 13 101 9 [1,3,0,0,0,0,7,5,0,6,8,2] [] Required := by
  refine splitGap ?_ step70929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70930⟩, step70931⟩, step70932⟩, step70933⟩, True.intro⟩, True.intro⟩, step70934⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14624 : Forces 13 101 8 [1,3,0,0,0,0,7,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step33042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33043⟩, step33044⟩, step33045⟩, step33046⟩, True.intro⟩, True.intro⟩, step33047⟩, True.intro⟩, step33048⟩, True.intro⟩
  decide +kernel

theorem step14625 : Forces 13 101 8 [1,3,0,0,0,0,0,5,7,6,0,2] [] Required := by
  refine priced 40 [(3,p 0xc98b50c5a462d055344d34518828c2),(1,p 0xc98b50c5a462d05533cd24418820c2),(1,p 0xc98b50c5a462d04d134d24318818c2)] ?_
  decide +kernel

theorem step33049 : Forces 13 101 9 [1,3,0,0,0,0,0,5,0,6,7,2] [8] Required := by
  refine priced 18 [(1,p 0x3262504d344f2c518828c2),(1,p 0x324a504d13cd24418820c2),(1,p 0x264a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step33050 : Forces 13 101 9 [1,3,8,0,0,0,0,5,0,6,7,2] [] Required := by
  refine priced 1 [(1,p 0x25291e6962108)] ?_
  decide +kernel

theorem step128736 : Forces 13 101 11 [1,3,0,8,0,0,0,5,0,6,7,2] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step128737 : Forces 13 101 11 [1,3,10,8,0,0,0,5,0,6,7,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step203120 : Forces 13 101 12 [1,3,0,8,10,0,0,5,0,6,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step203121 : Forces 13 101 12 [1,3,11,8,10,0,0,5,0,6,7,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step293835 : Forces 13 101 13 [1,3,0,8,10,11,0,5,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step293836 : Forces 13 101 13 [1,3,12,8,10,11,0,5,0,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step415684 : Forces 13 101 15 [1,3,0,8,10,11,12,5,0,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step415685 : Forces 13 101 15 [1,3,14,8,10,11,12,5,0,6,7,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step415686 : Forces 13 101 15 [1,3,0,8,10,11,12,5,14,6,7,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step372235 : Forces 13 101 14 [1,3,0,8,10,11,12,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step415684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415685⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415686⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293837 : Forces 13 101 13 [1,3,0,8,10,11,12,5,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step372235
  decide +kernel

theorem step293838 : Forces 13 101 13 [1,3,0,8,10,11,0,5,12,6,7,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step203122 : Forces 13 101 12 [1,3,0,8,10,11,0,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step293835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293836⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293837⟩, True.intro⟩, step293838⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293839 : Forces 13 101 13 [1,3,0,8,10,0,11,5,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step293840 : Forces 13 101 13 [1,3,12,8,10,0,11,5,0,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step415687 : Forces 13 101 15 [1,3,0,8,10,12,11,5,0,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step415688 : Forces 13 101 15 [1,3,14,8,10,12,11,5,0,6,7,2] [] Required := by
  refine collision 2 4 4 6 22 ?_
  decide +kernel

theorem step415689 : Forces 13 101 15 [1,3,0,8,10,12,11,5,14,6,7,2] [] Required := by
  refine collision 3 6 6 9 30 ?_
  decide +kernel

theorem step372236 : Forces 13 101 14 [1,3,0,8,10,12,11,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step415687 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415688⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415689⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293841 : Forces 13 101 13 [1,3,0,8,10,12,11,5,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step372236
  decide +kernel

theorem step293842 : Forces 13 101 13 [1,3,0,8,10,0,11,5,12,6,7,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step203123 : Forces 13 101 12 [1,3,0,8,10,0,11,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step293839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293840⟩, True.intro⟩, True.intro⟩, step293841⟩, True.intro⟩, True.intro⟩, step293842⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203124 : Forces 13 101 12 [1,3,0,8,10,0,0,5,11,6,7,2] [] Required := by
  refine priced 6 [(1,p 0x13447314318824418820c2)] ?_
  decide +kernel

theorem step128738 : Forces 13 101 11 [1,3,0,8,10,0,0,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step203120 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203121⟩, True.intro⟩, True.intro⟩, step203122⟩, step203123⟩, True.intro⟩, step203124⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203125 : Forces 13 101 12 [1,3,0,8,0,10,0,5,0,6,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step203126 : Forces 13 101 12 [1,3,11,8,0,10,0,5,0,6,7,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step293843 : Forces 13 101 13 [1,3,0,8,11,10,0,5,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step293844 : Forces 13 101 13 [1,3,12,8,11,10,0,5,0,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step415690 : Forces 13 101 15 [1,3,0,8,11,10,12,5,0,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step415691 : Forces 13 101 15 [1,3,14,8,11,10,12,5,0,6,7,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step415692 : Forces 13 101 15 [1,3,0,8,11,10,12,5,14,6,7,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step372237 : Forces 13 101 14 [1,3,0,8,11,10,12,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step415690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415691⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415692⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293845 : Forces 13 101 13 [1,3,0,8,11,10,12,5,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step372237
  decide +kernel

theorem step293846 : Forces 13 101 13 [1,3,0,8,11,10,0,5,12,6,7,2] [] Required := by
  refine priced 6 [(1,p 0x4c839839ca24418820c2)] ?_
  decide +kernel

theorem step203127 : Forces 13 101 12 [1,3,0,8,11,10,0,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step293843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293844⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293845⟩, True.intro⟩, step293846⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293847 : Forces 13 101 13 [1,3,0,8,0,10,11,5,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step293848 : Forces 13 101 13 [1,3,12,8,0,10,11,5,0,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step415693 : Forces 13 101 15 [1,3,0,8,12,10,11,5,0,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step415694 : Forces 13 101 15 [1,3,14,8,12,10,11,5,0,6,7,2] [] Required := by
  refine collision 0 4 5 8 26 ?_
  decide +kernel

theorem step415695 : Forces 13 101 15 [1,3,0,8,12,10,11,5,14,6,7,2] [] Required := by
  refine collision 3 5 8 10 20 ?_
  decide +kernel

theorem step372238 : Forces 13 101 14 [1,3,0,8,12,10,11,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step415693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415694⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415695⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293849 : Forces 13 101 13 [1,3,0,8,12,10,11,5,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step372238
  decide +kernel

theorem step293850 : Forces 13 101 13 [1,3,0,8,0,10,11,5,12,6,7,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step203128 : Forces 13 101 12 [1,3,0,8,0,10,11,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step293847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293848⟩, True.intro⟩, step293849⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293850⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203129 : Forces 13 101 12 [1,3,0,8,0,10,0,5,11,6,7,2] [] Required := by
  refine priced 10002 [(833,p 0x1320e61e314824418820c2),(834,p 0x111ce61a314824418820c2),(2500,p 0x739c294a)] ?_
  decide +kernel

theorem step128739 : Forces 13 101 11 [1,3,0,8,0,10,0,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step203125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203126⟩, True.intro⟩, step203127⟩, True.intro⟩, step203128⟩, True.intro⟩, step203129⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128740 : Forces 13 101 11 [1,3,0,8,0,0,10,5,0,6,7,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step128741 : Forces 13 101 11 [1,3,0,8,0,0,0,5,10,6,7,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step70935 : Forces 13 101 10 [1,3,0,8,0,0,0,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step128736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128737⟩, True.intro⟩, step128738⟩, step128739⟩, step128740⟩, True.intro⟩, step128741⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33051 : Forces 13 101 9 [1,3,0,8,0,0,0,5,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step70935
  decide +kernel

theorem step128742 : Forces 13 101 11 [1,3,0,0,8,0,0,5,0,6,7,2] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step128743 : Forces 13 101 11 [1,3,10,0,8,0,0,5,0,6,7,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step203130 : Forces 13 101 12 [1,3,0,10,8,0,0,5,0,6,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step203131 : Forces 13 101 12 [1,3,11,10,8,0,0,5,0,6,7,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step293851 : Forces 13 101 13 [1,3,0,10,8,11,0,5,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step293852 : Forces 13 101 13 [1,3,12,10,8,11,0,5,0,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step415696 : Forces 13 101 15 [1,3,0,10,8,11,12,5,0,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step415697 : Forces 13 101 15 [1,3,14,10,8,11,12,5,0,6,7,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step415698 : Forces 13 101 15 [1,3,0,10,8,11,12,5,14,6,7,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step372239 : Forces 13 101 14 [1,3,0,10,8,11,12,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step415696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415697⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415698⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293853 : Forces 13 101 13 [1,3,0,10,8,11,12,5,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step372239
  decide +kernel

theorem step293854 : Forces 13 101 13 [1,3,0,10,8,11,0,5,12,6,7,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step203132 : Forces 13 101 12 [1,3,0,10,8,11,0,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step293851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293852⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293853⟩, True.intro⟩, step293854⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293855 : Forces 13 101 13 [1,3,0,10,8,0,11,5,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step293856 : Forces 13 101 13 [1,3,12,10,8,0,11,5,0,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step415699 : Forces 13 101 15 [1,3,0,10,8,12,11,5,0,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step415700 : Forces 13 101 15 [1,3,14,10,8,12,11,5,0,6,7,2] [] Required := by
  refine collision 0 4 5 8 28 ?_
  decide +kernel

theorem step415701 : Forces 13 101 15 [1,3,0,10,8,12,11,5,14,6,7,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step372240 : Forces 13 101 14 [1,3,0,10,8,12,11,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step415699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415700⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415701⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293857 : Forces 13 101 13 [1,3,0,10,8,12,11,5,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step372240
  decide +kernel

theorem step293858 : Forces 13 101 13 [1,3,0,10,8,0,11,5,12,6,7,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step203133 : Forces 13 101 12 [1,3,0,10,8,0,11,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step293855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293856⟩, True.intro⟩, True.intro⟩, step293857⟩, True.intro⟩, True.intro⟩, step293858⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203134 : Forces 13 101 12 [1,3,0,10,8,0,0,5,11,6,7,2] [] Required := by
  refine priced 6 [(1,p 0x13447314318824418820c2)] ?_
  decide +kernel

theorem step128744 : Forces 13 101 11 [1,3,0,10,8,0,0,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step203130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203131⟩, True.intro⟩, True.intro⟩, step203132⟩, step203133⟩, True.intro⟩, step203134⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203135 : Forces 13 101 12 [1,3,0,0,8,10,0,5,0,6,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step203136 : Forces 13 101 12 [1,3,11,0,8,10,0,5,0,6,7,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step293859 : Forces 13 101 13 [1,3,0,11,8,10,0,5,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step293860 : Forces 13 101 13 [1,3,12,11,8,10,0,5,0,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step415702 : Forces 13 101 15 [1,3,0,11,8,10,12,5,0,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step415703 : Forces 13 101 15 [1,3,14,11,8,10,12,5,0,6,7,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step415704 : Forces 13 101 15 [1,3,0,11,8,10,12,5,14,6,7,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step372241 : Forces 13 101 14 [1,3,0,11,8,10,12,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step415702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415703⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415704⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293861 : Forces 13 101 13 [1,3,0,11,8,10,12,5,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step372241
  decide +kernel

theorem step293862 : Forces 13 101 13 [1,3,0,11,8,10,0,5,12,6,7,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step203137 : Forces 13 101 12 [1,3,0,11,8,10,0,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step293859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293860⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293861⟩, True.intro⟩, step293862⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293863 : Forces 13 101 13 [1,3,0,0,8,10,11,5,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step293864 : Forces 13 101 13 [1,3,12,0,8,10,11,5,0,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step415705 : Forces 13 101 15 [1,3,0,12,8,10,11,5,0,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step415706 : Forces 13 101 15 [1,3,14,12,8,10,11,5,0,6,7,2] [] Required := by
  refine collision 2 4 5 8 26 ?_
  decide +kernel

theorem step415707 : Forces 13 101 15 [1,3,0,12,8,10,11,5,14,6,7,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step372242 : Forces 13 101 14 [1,3,0,12,8,10,11,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step415705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415706⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415707⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293865 : Forces 13 101 13 [1,3,0,12,8,10,11,5,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step372242
  decide +kernel

theorem step293866 : Forces 13 101 13 [1,3,0,0,8,10,11,5,12,6,7,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step203138 : Forces 13 101 12 [1,3,0,0,8,10,11,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step293863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293864⟩, step293865⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293866⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203139 : Forces 13 101 12 [1,3,0,0,8,10,0,5,11,6,7,2] [] Required := by
  refine priced 3 [(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step128745 : Forces 13 101 11 [1,3,0,0,8,10,0,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step203135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203136⟩, step203137⟩, True.intro⟩, True.intro⟩, step203138⟩, True.intro⟩, step203139⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128746 : Forces 13 101 11 [1,3,0,0,8,0,10,5,0,6,7,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step128747 : Forces 13 101 11 [1,3,0,0,8,0,0,5,10,6,7,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step70936 : Forces 13 101 10 [1,3,0,0,8,0,0,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step128742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128743⟩, step128744⟩, True.intro⟩, step128745⟩, step128746⟩, True.intro⟩, step128747⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33052 : Forces 13 101 9 [1,3,0,0,8,0,0,5,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step70936
  decide +kernel

theorem step128748 : Forces 13 101 11 [1,3,0,0,0,8,0,5,0,6,7,2] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step128749 : Forces 13 101 11 [1,3,10,0,0,8,0,5,0,6,7,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step203140 : Forces 13 101 12 [1,3,0,10,0,8,0,5,0,6,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step203141 : Forces 13 101 12 [1,3,11,10,0,8,0,5,0,6,7,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step293867 : Forces 13 101 13 [1,3,0,10,11,8,0,5,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step293868 : Forces 13 101 13 [1,3,12,10,11,8,0,5,0,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step415708 : Forces 13 101 15 [1,3,0,10,11,8,12,5,0,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step415709 : Forces 13 101 15 [1,3,14,10,11,8,12,5,0,6,7,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step415710 : Forces 13 101 15 [1,3,0,10,11,8,12,5,14,6,7,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step372243 : Forces 13 101 14 [1,3,0,10,11,8,12,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step415708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415709⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415710⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293869 : Forces 13 101 13 [1,3,0,10,11,8,12,5,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step372243
  decide +kernel

theorem step293870 : Forces 13 101 13 [1,3,0,10,11,8,0,5,12,6,7,2] [] Required := by
  refine priced 6 [(1,p 0x4c839839ca24418820c2)] ?_
  decide +kernel

theorem step203142 : Forces 13 101 12 [1,3,0,10,11,8,0,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step293867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293868⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293869⟩, True.intro⟩, step293870⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293871 : Forces 13 101 13 [1,3,0,10,0,8,11,5,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step293872 : Forces 13 101 13 [1,3,12,10,0,8,11,5,0,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step415711 : Forces 13 101 15 [1,3,0,10,12,8,11,5,0,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step415712 : Forces 13 101 15 [1,3,14,10,12,8,11,5,0,6,7,2] [] Required := by
  refine collision 2 4 5 8 24 ?_
  decide +kernel

theorem step415713 : Forces 13 101 15 [1,3,0,10,12,8,11,5,14,6,7,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step372244 : Forces 13 101 14 [1,3,0,10,12,8,11,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step415711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415712⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415713⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293873 : Forces 13 101 13 [1,3,0,10,12,8,11,5,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step372244
  decide +kernel

theorem step293874 : Forces 13 101 13 [1,3,0,10,0,8,11,5,12,6,7,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step203143 : Forces 13 101 12 [1,3,0,10,0,8,11,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step293871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293872⟩, True.intro⟩, step293873⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293874⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203144 : Forces 13 101 12 [1,3,0,10,0,8,0,5,11,6,7,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step128750 : Forces 13 101 11 [1,3,0,10,0,8,0,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step203140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203141⟩, True.intro⟩, step203142⟩, True.intro⟩, step203143⟩, True.intro⟩, step203144⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203145 : Forces 13 101 12 [1,3,0,0,10,8,0,5,0,6,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step203146 : Forces 13 101 12 [1,3,11,0,10,8,0,5,0,6,7,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step293875 : Forces 13 101 13 [1,3,0,11,10,8,0,5,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step293876 : Forces 13 101 13 [1,3,12,11,10,8,0,5,0,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step415714 : Forces 13 101 15 [1,3,0,11,10,8,12,5,0,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step415715 : Forces 13 101 15 [1,3,14,11,10,8,12,5,0,6,7,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step415716 : Forces 13 101 15 [1,3,0,11,10,8,12,5,14,6,7,2] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step372245 : Forces 13 101 14 [1,3,0,11,10,8,12,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step415714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415715⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415716⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293877 : Forces 13 101 13 [1,3,0,11,10,8,12,5,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step372245
  decide +kernel

theorem step293878 : Forces 13 101 13 [1,3,0,11,10,8,0,5,12,6,7,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step203147 : Forces 13 101 12 [1,3,0,11,10,8,0,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step293875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293876⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293877⟩, True.intro⟩, step293878⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293879 : Forces 13 101 13 [1,3,0,0,10,8,11,5,0,6,7,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step293880 : Forces 13 101 13 [1,3,12,0,10,8,11,5,0,6,7,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step415717 : Forces 13 101 15 [1,3,0,12,10,8,11,5,0,6,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step415718 : Forces 13 101 15 [1,3,14,12,10,8,11,5,0,6,7,2] [] Required := by
  refine collision 1 4 4 7 29 ?_
  decide +kernel

theorem step415719 : Forces 13 101 15 [1,3,0,12,10,8,11,5,14,6,7,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step372246 : Forces 13 101 14 [1,3,0,12,10,8,11,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step415717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415718⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415719⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293881 : Forces 13 101 13 [1,3,0,12,10,8,11,5,0,6,7,2] [] Required := by
  refine advance 9 11 ?_ step372246
  decide +kernel

theorem step293882 : Forces 13 101 13 [1,3,0,0,10,8,11,5,12,6,7,2] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step203148 : Forces 13 101 12 [1,3,0,0,10,8,11,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step293879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293880⟩, step293881⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293882⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step203149 : Forces 13 101 12 [1,3,0,0,10,8,0,5,11,6,7,2] [] Required := by
  refine priced 3 [(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step128751 : Forces 13 101 11 [1,3,0,0,10,8,0,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step203145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step203146⟩, step203147⟩, True.intro⟩, True.intro⟩, step203148⟩, True.intro⟩, step203149⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128752 : Forces 13 101 11 [1,3,0,0,0,8,10,5,0,6,7,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step128753 : Forces 13 101 11 [1,3,0,0,0,8,0,5,10,6,7,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step70937 : Forces 13 101 10 [1,3,0,0,0,8,0,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step128748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128749⟩, step128750⟩, step128751⟩, True.intro⟩, step128752⟩, True.intro⟩, step128753⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step33053 : Forces 13 101 9 [1,3,0,0,0,8,0,5,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step70937
  decide +kernel

theorem step33054 : Forces 13 101 9 [1,3,0,0,0,0,8,5,0,6,7,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step33055 : Forces 13 101 9 [1,3,0,0,0,0,0,5,8,6,7,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step14626 : Forces 13 101 8 [1,3,0,0,0,0,0,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step33049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33050⟩, step33051⟩, step33052⟩, step33053⟩, step33054⟩, True.intro⟩, step33055⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14627 : Forces 13 101 8 [1,3,0,0,0,0,0,5,0,0,6,2] [7] Required := by
  refine priced 18 [(1,p 0xcb262504d344f2c518828c2),(1,p 0xcb24a504d13cd24418820c2),(1,p 0xca64a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step14628 : Forces 13 101 8 [1,3,7,0,0,0,0,5,0,0,6,2] [] Required := by
  refine priced 2 [(1,p 0x1725291e6962108),(1,p 0x25291e6962108)] ?_
  decide +kernel

end Pure13L101
