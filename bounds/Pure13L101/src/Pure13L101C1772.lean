import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step19712 : Forces 13 101 8 [2,1,0,5,0,0,6,0,0,0,0,4] [7] Required := by
  refine priced 18 [(1,p 0x1965964941c9a239482c518828c2),(1,p 0x196594c941c89e314824418820c2),(1,p 0x196534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step19713 : Forces 13 101 8 [2,1,7,5,0,0,6,0,0,0,0,4] [] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e4d11ca40a51852882942),(1,p 0x196594c941c89e3148),(1,p 0x196534c841c79a2948)] ?_
  decide +kernel

theorem step19714 : Forces 13 101 8 [2,1,0,5,7,0,6,0,0,0,0,4] [] Required := by
  refine priced 10002 [(95,p 0xcb2cb2620e54931449883c718838c2),(572,p 0xcb2cb24a0e4c831439882c518828c2),(381,p 0xcb2caa4a0e44831439882c518828c2),(952,p 0x2e5294)] ?_
  decide +kernel

theorem step19715 : Forces 13 101 8 [2,1,0,5,0,7,6,0,0,0,0,4] [] Required := by
  refine priced 6 [(1,p 0xcb2baa4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step44283 : Forces 13 101 9 [2,1,0,5,0,0,6,7,0,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c9a239482c518828c2),(1,p 0xcb2c92940949c89e314824418820c2),(1,p 0x6594c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step44284 : Forces 13 101 9 [2,1,8,5,0,0,6,7,0,0,0,4] [] Required := by
  refine collision 2 4 6 8 13 ?_
  decide +kernel

theorem step44285 : Forces 13 101 9 [2,1,0,5,8,0,6,7,0,0,0,4] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step44286 : Forces 13 101 9 [2,1,0,5,0,8,6,7,0,0,0,4] [] Required := by
  refine priced 10003 [(417,p 0x65964c4a0524e292622414834618830c2),(833,p 0x32cae525025271e314824418820c2),(417,p 0x2e5294)] ?_
  decide +kernel

theorem step44287 : Forces 13 101 9 [2,1,0,5,0,0,6,7,8,0,0,4] [] Required := by
  refine priced 10003 [(455,p 0x659314918a40a51c9a241482c518828c2),(227,p 0x32c98a48a52089e39482c518820c2),(227,p 0x32c98a48a52089e394824418820c2),(455,p 0x1964b52489a314824418820c2),(1363,p 0x5ad6)] ?_
  decide +kernel

theorem step44288 : Forces 13 101 9 [2,1,0,5,0,0,6,7,0,8,0,4] [] Required := by
  refine priced 10001 [(667,p 0x64c5a8c96940a49c9a241482c518828c2),(333,p 0x64c5a8a94940949c89e314824418820c2),(333,p 0x64c5a8a94940949c89a294824418820c2)] ?_
  decide +kernel

theorem step91289 : Forces 13 101 10 [2,1,0,5,0,0,6,7,0,0,8,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step91290 : Forces 13 101 10 [2,1,9,5,0,0,6,7,0,0,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step91291 : Forces 13 101 10 [2,1,0,5,9,0,6,7,0,0,8,4] [] Required := by
  refine priced 10000 [(370,p 0x1964c4a04a4e4c831441882c518828c2),(371,p 0x1964c4a04a4e4c831439882c518828c2),(370,p 0x1964a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step91292 : Forces 13 101 10 [2,1,0,5,0,9,6,7,0,0,8,4] [] Required := by
  refine priced 10002 [(476,p 0x1964b4a0524e25262241482c518828c2),(714,p 0xcae525025271e314824418820c2),(239,p 0xcaa4a5025271e314824418820c2)] ?_
  decide +kernel

theorem step91293 : Forces 13 101 10 [2,1,0,5,0,0,6,7,9,0,8,4] [] Required := by
  refine priced 10002 [(794,p 0x19314916a40a51c9a239482c518828c2),(105,p 0x19314916a40a51c99e314824418820c2),(212,p 0xc96a48a52099e314824418820c2),(159,p 0x64a52489a294824418820c2)] ?_
  decide +kernel

theorem step154846 : Forces 13 101 11 [2,1,0,5,0,0,6,7,0,9,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step154847 : Forces 13 101 11 [2,1,10,5,0,0,6,7,0,9,8,4] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step154848 : Forces 13 101 11 [2,1,0,5,10,0,6,7,0,9,8,4] [] Required := by
  refine priced 9 [(1,p 0x64b4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step236733 : Forces 13 101 12 [2,1,0,5,0,10,6,7,0,9,8,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step236734 : Forces 13 101 12 [2,1,11,5,0,10,6,7,0,9,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step236735 : Forces 13 101 12 [2,1,0,5,11,10,6,7,0,9,8,4] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step236736 : Forces 13 101 12 [2,1,0,5,0,10,6,7,11,9,8,4] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step154849 : Forces 13 101 11 [2,1,0,5,0,10,6,7,0,9,8,4] [] Required := by
  refine splitGap ?_ step236733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step236734⟩, True.intro⟩, step236735⟩, True.intro⟩, True.intro⟩, True.intro⟩, step236736⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154850 : Forces 13 101 11 [2,1,0,5,0,0,6,7,10,9,8,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step91294 : Forces 13 101 10 [2,1,0,5,0,0,6,7,0,9,8,4] [] Required := by
  refine splitGap ?_ step154846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154847⟩, True.intro⟩, step154848⟩, step154849⟩, True.intro⟩, True.intro⟩, step154850⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44289 : Forces 13 101 9 [2,1,0,5,0,0,6,7,0,0,8,4] [] Required := by
  refine splitGap ?_ step91289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91290⟩, True.intro⟩, step91291⟩, step91292⟩, True.intro⟩, True.intro⟩, step91293⟩, step91294⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19716 : Forces 13 101 8 [2,1,0,5,0,0,6,7,0,0,0,4] [] Required := by
  refine splitGap ?_ step44283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44284⟩, True.intro⟩, step44285⟩, step44286⟩, True.intro⟩, True.intro⟩, step44287⟩, step44288⟩, step44289⟩, True.intro⟩
  decide +kernel

theorem step19717 : Forces 13 101 8 [2,1,0,5,0,0,6,0,7,0,0,4] [] Required := by
  refine priced 9 [(1,p 0xcb262925ca41c99e39482c518828c2)] ?_
  decide +kernel

theorem step44290 : Forces 13 101 9 [2,1,0,5,0,0,6,0,0,7,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c9a239482c518828c2),(1,p 0xc98b5194c941c89e314824418820c2),(1,p 0xc98b5134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step44291 : Forces 13 101 9 [2,1,8,5,0,0,6,0,0,7,0,4] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4d11ca40a51852882942),(1,p 0xc98b5194c941c89e3148),(1,p 0xc98b5134c841c79a2948)] ?_
  decide +kernel

theorem step44292 : Forces 13 101 9 [2,1,0,5,8,0,6,0,0,7,0,4] [] Required := by
  refine priced 51 [(3,p 0x64c5a8cae520e4c831441882c518828c2),(2,p 0x64c5a8caa4a0e44731439882c518828c2),(1,p 0x64c5a8caa4a0e447314398824418820c2)] ?_
  decide +kernel

theorem step44293 : Forces 13 101 9 [2,1,0,5,0,8,6,0,0,7,0,4] [] Required := by
  refine priced 6 [(1,p 0x64c5a8baa4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step91295 : Forces 13 101 10 [2,1,0,5,0,0,6,8,0,7,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step91296 : Forces 13 101 10 [2,1,9,5,0,0,6,8,0,7,0,4] [] Required := by
  refine collision 2 4 6 8 14 ?_
  decide +kernel

theorem step91297 : Forces 13 101 10 [2,1,0,5,9,0,6,8,0,7,0,4] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step91298 : Forces 13 101 10 [2,1,0,5,0,9,6,8,0,7,0,4] [] Required := by
  refine priced 10000 [(667,p 0x3262d464b4a0524e25262239482c518828c2),(444,p 0x19316a2e525025271e314824418820c2),(222,p 0xc98b51525281e314824418820c2)] ?_
  decide +kernel

theorem step91299 : Forces 13 101 10 [2,1,0,5,0,0,6,8,9,7,0,4] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step154851 : Forces 13 101 11 [2,1,0,5,0,0,6,8,0,7,9,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step154852 : Forces 13 101 11 [2,1,10,5,0,0,6,8,0,7,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step154853 : Forces 13 101 11 [2,1,0,5,10,0,6,8,0,7,9,4] [] Required := by
  refine priced 9 [(1,p 0x64b4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step154854 : Forces 13 101 11 [2,1,0,5,0,10,6,8,0,7,9,4] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step154855 : Forces 13 101 11 [2,1,0,5,0,0,6,8,10,7,9,4] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step91300 : Forces 13 101 10 [2,1,0,5,0,0,6,8,0,7,9,4] [] Required := by
  refine splitGap ?_ step154851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154852⟩, True.intro⟩, step154853⟩, step154854⟩, True.intro⟩, True.intro⟩, step154855⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44294 : Forces 13 101 9 [2,1,0,5,0,0,6,8,0,7,0,4] [] Required := by
  refine splitGap ?_ step91295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91296⟩, True.intro⟩, step91297⟩, step91298⟩, True.intro⟩, True.intro⟩, step91299⟩, True.intro⟩, step91300⟩, True.intro⟩
  decide +kernel

theorem step44295 : Forces 13 101 9 [2,1,0,5,0,0,6,0,8,7,0,4] [] Required := by
  refine priced 9997 [(370,p 0x64c5a862d264a41c99e39482c518828c2),(371,p 0x64c5a862d254a41c89e394824418820c2),(740,p 0x64c5a862d24c941c89e314824418820c2)] ?_
  decide +kernel

theorem step91301 : Forces 13 101 10 [2,1,0,5,0,0,6,0,0,7,8,4] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step91302 : Forces 13 101 10 [2,1,9,5,0,0,6,0,0,7,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step91303 : Forces 13 101 10 [2,1,0,5,9,0,6,0,0,7,8,4] [] Required := by
  refine priced 8 [(1,p 0xcaa520e44831439882c518820c2)] ?_
  decide +kernel

theorem step91304 : Forces 13 101 10 [2,1,0,5,0,9,6,0,0,7,8,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step91305 : Forces 13 101 10 [2,1,0,5,0,0,6,9,0,7,8,4] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step91306 : Forces 13 101 10 [2,1,0,5,0,0,6,0,9,7,8,4] [] Required := by
  refine priced 10001 [(278,p 0x64b41c9a239482c518828c2),(92,p 0x5ca41c89e39482c518828c2),(278,p 0x5ca41c89e39482c518820c2),(741,p 0x4c941c89e314824418820c2),(463,p 0x1a294a)] ?_
  decide +kernel

theorem step44296 : Forces 13 101 9 [2,1,0,5,0,0,6,0,0,7,8,4] [] Required := by
  refine splitGap ?_ step91301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91302⟩, True.intro⟩, step91303⟩, step91304⟩, True.intro⟩, step91305⟩, step91306⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19718 : Forces 13 101 8 [2,1,0,5,0,0,6,0,0,7,0,4] [] Required := by
  refine splitGap ?_ step44290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44291⟩, True.intro⟩, step44292⟩, step44293⟩, True.intro⟩, step44294⟩, step44295⟩, True.intro⟩, step44296⟩, True.intro⟩
  decide +kernel

theorem step44297 : Forces 13 101 9 [2,1,0,5,0,0,6,0,0,0,7,4] [8] Required := by
  refine priced 18 [(1,p 0x65964941c9a239482c518828c2),(1,p 0x6594c941c89e314824418820c2),(1,p 0x6534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step44298 : Forces 13 101 9 [2,1,8,5,0,0,6,0,0,0,7,4] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step44299 : Forces 13 101 9 [2,1,0,5,8,0,6,0,0,0,7,4] [] Required := by
  refine priced 9 [(1,p 0x32cae4a0e44831439882c518828c2),(1,p 0x154c8420318c)] ?_
  decide +kernel

theorem step91307 : Forces 13 101 10 [2,1,0,5,0,8,6,0,0,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step91308 : Forces 13 101 10 [2,1,9,5,0,8,6,0,0,0,7,4] [] Required := by
  refine collision 2 4 5 7 14 ?_
  decide +kernel

theorem step91309 : Forces 13 101 10 [2,1,0,5,9,8,6,0,0,0,7,4] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step154856 : Forces 13 101 11 [2,1,0,5,0,8,6,9,0,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step154857 : Forces 13 101 11 [2,1,10,5,0,8,6,9,0,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step154858 : Forces 13 101 11 [2,1,0,5,10,8,6,9,0,0,7,4] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step154859 : Forces 13 101 11 [2,1,0,5,0,8,6,9,10,0,7,4] [] Required := by
  refine priced 10000 [(95,p 0xc98a48c5205a8e29462649483c718838c2),(1048,p 0x32629229481e394824418820c2),(381,p 0x1929491e314824418820c2)] ?_
  decide +kernel

theorem step332289 : Forces 13 101 13 [2,1,0,5,0,8,6,9,0,10,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step332290 : Forces 13 101 13 [2,1,12,5,0,8,6,9,0,10,7,4] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step332291 : Forces 13 101 13 [2,1,0,5,12,8,6,9,0,10,7,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step332292 : Forces 13 101 13 [2,1,0,5,0,8,6,9,12,10,7,4] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step236737 : Forces 13 101 12 [2,1,0,5,0,8,6,9,0,10,7,4] [] Required := by
  refine splitGap ?_ step332289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332290⟩, True.intro⟩, step332291⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332292⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154860 : Forces 13 101 11 [2,1,0,5,0,8,6,9,0,10,7,4] [] Required := by
  refine advance 10 12 ?_ step236737
  decide +kernel

theorem step91310 : Forces 13 101 10 [2,1,0,5,0,8,6,9,0,0,7,4] [] Required := by
  refine splitGap ?_ step154856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154857⟩, True.intro⟩, step154858⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154859⟩, step154860⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91311 : Forces 13 101 10 [2,1,0,5,0,8,6,0,9,0,7,4] [] Required := by
  refine priced 9997 [(370,p 0x1931492a4a0e25062239482c518828c2),(741,p 0x1931492a4a0e25061e394824418820c2),(370,p 0x193149264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step154861 : Forces 13 101 11 [2,1,0,5,0,8,6,0,0,9,7,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step154862 : Forces 13 101 11 [2,1,10,5,0,8,6,0,0,9,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step154863 : Forces 13 101 11 [2,1,0,5,10,8,6,0,0,9,7,4] [] Required := by
  refine priced 10002 [(476,p 0x657290712830841442082c518828c2),(476,p 0x194c941c420c24418820c2),(477,p 0x174c941c420c24418820c2)] ?_
  decide +kernel

theorem step154864 : Forces 13 101 11 [2,1,0,5,0,8,6,10,0,9,7,4] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step154865 : Forces 13 101 11 [2,1,0,5,0,8,6,0,10,9,7,4] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step91312 : Forces 13 101 10 [2,1,0,5,0,8,6,0,0,9,7,4] [] Required := by
  refine splitGap ?_ step154861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154862⟩, True.intro⟩, step154863⟩, True.intro⟩, True.intro⟩, step154864⟩, step154865⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44300 : Forces 13 101 9 [2,1,0,5,0,8,6,0,0,0,7,4] [] Required := by
  refine splitGap ?_ step91307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91308⟩, True.intro⟩, step91309⟩, True.intro⟩, True.intro⟩, step91310⟩, step91311⟩, step91312⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91313 : Forces 13 101 10 [2,1,0,5,0,0,6,8,0,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step91314 : Forces 13 101 10 [2,1,9,5,0,0,6,8,0,0,7,4] [] Required := by
  refine collision 2 4 6 8 14 ?_
  decide +kernel

theorem step91315 : Forces 13 101 10 [2,1,0,5,9,0,6,8,0,0,7,4] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step154866 : Forces 13 101 11 [2,1,0,5,0,9,6,8,0,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step154867 : Forces 13 101 11 [2,1,10,5,0,9,6,8,0,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step154868 : Forces 13 101 11 [2,1,0,5,10,9,6,8,0,0,7,4] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step154869 : Forces 13 101 11 [2,1,0,5,0,9,6,8,10,0,7,4] [] Required := by
  refine priced 10000 [(667,p 0x64c5245a9029472239482c518828c2),(666,p 0x325a9229481e314824418820c2)] ?_
  decide +kernel

theorem step332293 : Forces 13 101 13 [2,1,0,5,0,9,6,8,0,10,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step332294 : Forces 13 101 13 [2,1,12,5,0,9,6,8,0,10,7,4] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step332295 : Forces 13 101 13 [2,1,0,5,12,9,6,8,0,10,7,4] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step332296 : Forces 13 101 13 [2,1,0,5,0,9,6,8,12,10,7,4] [] Required := by
  refine priced 10000 [(526,p 0x2241482c418820c2),(1053,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step236738 : Forces 13 101 12 [2,1,0,5,0,9,6,8,0,10,7,4] [] Required := by
  refine splitGap ?_ step332293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332294⟩, True.intro⟩, step332295⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332296⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step154870 : Forces 13 101 11 [2,1,0,5,0,9,6,8,0,10,7,4] [] Required := by
  refine advance 10 12 ?_ step236738
  decide +kernel

theorem step91316 : Forces 13 101 10 [2,1,0,5,0,9,6,8,0,0,7,4] [] Required := by
  refine splitGap ?_ step154866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154867⟩, True.intro⟩, step154868⟩, True.intro⟩, True.intro⟩, True.intro⟩, step154869⟩, step154870⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91317 : Forces 13 101 10 [2,1,0,5,0,0,6,8,9,0,7,4] [] Required := by
  refine priced 10002 [(159,p 0x19314918a40b51c9a239482c518828c2),(635,p 0x19314916a40a51c9a239482c518828c2),(317,p 0xc96a48a52099e314824418820c2),(159,p 0x64a52489a294824418820c2)] ?_
  decide +kernel

theorem step154871 : Forces 13 101 11 [2,1,0,5,0,0,6,8,0,9,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step154872 : Forces 13 101 11 [2,1,10,5,0,0,6,8,0,9,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step154873 : Forces 13 101 11 [2,1,0,5,10,0,6,8,0,9,7,4] [] Required := by
  refine priced 10000 [(139,p 0x64c4a05a4e4c831441882c518828c2),(417,p 0x64b4a0524e4c831441882c518828c2),(138,p 0x64b4a0524e44831439882c518828c2),(417,p 0x64a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step154874 : Forces 13 101 11 [2,1,0,5,0,10,6,8,0,9,7,4] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step154875 : Forces 13 101 11 [2,1,0,5,0,0,6,8,10,9,7,4] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step91318 : Forces 13 101 10 [2,1,0,5,0,0,6,8,0,9,7,4] [] Required := by
  refine splitGap ?_ step154871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154872⟩, True.intro⟩, step154873⟩, step154874⟩, True.intro⟩, True.intro⟩, step154875⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44301 : Forces 13 101 9 [2,1,0,5,0,0,6,8,0,0,7,4] [] Required := by
  refine splitGap ?_ step91313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91314⟩, True.intro⟩, step91315⟩, step91316⟩, True.intro⟩, True.intro⟩, step91317⟩, step91318⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44302 : Forces 13 101 9 [2,1,0,5,0,0,6,0,8,0,7,4] [] Required := by
  refine priced 10000 [(435,p 0x3262925ca41c9a239482c518828c2),(435,p 0x32629254941c99e39482c518820c2),(434,p 0x32629254941c89e314824418820c2)] ?_
  decide +kernel

theorem step91319 : Forces 13 101 10 [2,1,0,5,0,0,6,0,0,8,7,4] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step91320 : Forces 13 101 10 [2,1,9,5,0,0,6,0,0,8,7,4] [] Required := by
  refine collision 1 4 9 11 15 ?_
  decide +kernel

theorem step154876 : Forces 13 101 11 [2,1,0,5,9,0,6,0,0,8,7,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step154877 : Forces 13 101 11 [2,1,10,5,9,0,6,0,0,8,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step154878 : Forces 13 101 11 [2,1,0,5,9,10,6,0,0,8,7,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step154879 : Forces 13 101 11 [2,1,0,5,9,0,6,10,0,8,7,4] [] Required := by
  refine priced 9 [(1,p 0x64b4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step154880 : Forces 13 101 11 [2,1,0,5,9,0,6,0,10,8,7,4] [] Required := by
  refine priced 10001 [(323,p 0x325a0e4c831441882c518828c2),(645,p 0x2a4a0e44731439882c518820c2),(322,p 0x2a4a0e447314398824418820c2)] ?_
  decide +kernel

theorem step91321 : Forces 13 101 10 [2,1,0,5,9,0,6,0,0,8,7,4] [] Required := by
  refine splitGap ?_ step154876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step154877⟩, True.intro⟩, True.intro⟩, step154878⟩, True.intro⟩, step154879⟩, step154880⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91322 : Forces 13 101 10 [2,1,0,5,0,9,6,0,0,8,7,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step91323 : Forces 13 101 10 [2,1,0,5,0,0,6,9,0,8,7,4] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step91324 : Forces 13 101 10 [2,1,0,5,0,0,6,0,9,8,7,4] [] Required := by
  refine priced 10004 [(455,p 0x64a41c9a239482c518828c2),(151,p 0x54941c89e39482c518828c2),(303,p 0x54941c89e394824418820c2),(455,p 0x4c941c89e314824418820c2)] ?_
  decide +kernel

theorem step44303 : Forces 13 101 9 [2,1,0,5,0,0,6,0,0,8,7,4] [] Required := by
  refine splitGap ?_ step91319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91320⟩, True.intro⟩, step91321⟩, step91322⟩, True.intro⟩, step91323⟩, step91324⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19719 : Forces 13 101 8 [2,1,0,5,0,0,6,0,0,0,7,4] [] Required := by
  refine splitGap ?_ step44297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44298⟩, True.intro⟩, step44299⟩, step44300⟩, True.intro⟩, step44301⟩, step44302⟩, step44303⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8979 : Forces 13 101 7 [2,1,0,5,0,0,6,0,0,0,0,4] [] Required := by
  refine splitGap ?_ step19712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19713⟩, True.intro⟩, step19714⟩, step19715⟩, True.intro⟩, step19716⟩, step19717⟩, step19718⟩, step19719⟩, True.intro⟩
  decide +kernel

end Pure13L101
