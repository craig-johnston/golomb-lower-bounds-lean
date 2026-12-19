import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step19848 : Forces 13 101 8 [2,1,0,6,0,0,5,0,0,0,0,4] [7] Required := by
  refine priced 18 [(1,p 0x1965964941c9a239482c518828c2),(1,p 0x196594c941c89e314824418820c2),(1,p 0x196534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step19849 : Forces 13 101 8 [2,1,7,6,0,0,5,0,0,0,0,4] [] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e4d11ca40a51852882942),(1,p 0x196594c941c89e3148),(1,p 0x196534c841c79a2948)] ?_
  decide +kernel

theorem step19850 : Forces 13 101 8 [2,1,0,6,7,0,5,0,0,0,0,4] [] Required := by
  refine priced 10002 [(95,p 0xcb2cb2620e54931449883c718838c2),(572,p 0xcb2cb24a0e4c831439882c518828c2),(381,p 0xcb2caa4a0e44831439882c518828c2),(952,p 0x2e5294)] ?_
  decide +kernel

theorem step19851 : Forces 13 101 8 [2,1,0,6,0,7,5,0,0,0,0,4] [] Required := by
  refine priced 10003 [(556,p 0xcb2caa4a0e25061e394824418820c2),(1111,p 0xcb2ba64a0e21061e394824418820c2),(555,p 0x5ca5284210)] ?_
  decide +kernel

theorem step44717 : Forces 13 101 9 [2,1,0,6,0,0,5,7,0,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c9a239482c518828c2),(1,p 0xcb2c92940949c89e314824418820c2),(1,p 0x6594c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step44718 : Forces 13 101 9 [2,1,8,6,0,0,5,7,0,0,0,4] [] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e4d11ca40a51852882942),(1,p 0xcb2c92940949c89e3148),(1,p 0x6594c94a079a2948)] ?_
  decide +kernel

theorem step44719 : Forces 13 101 9 [2,1,0,6,8,0,5,7,0,0,0,4] [] Required := by
  refine priced 10001 [(556,p 0x65964c4a0524e4c831441882c518828c2),(555,p 0x65964a4a04a4e44831439882c518828c2),(556,p 0x2e5294)] ?_
  decide +kernel

theorem step44720 : Forces 13 101 9 [2,1,0,6,0,8,5,7,0,0,0,4] [] Required := by
  refine priced 10003 [(417,p 0x65964c4a0524e292622414834618830c2),(833,p 0x32cae525025271e314824418820c2),(417,p 0x2e5294)] ?_
  decide +kernel

theorem step44721 : Forces 13 101 9 [2,1,0,6,0,0,5,7,8,0,0,4] [] Required := by
  refine priced 10003 [(455,p 0x659314918a40a51c9a241482c518828c2),(227,p 0x32c98a48a52089e39482c518820c2),(227,p 0x32c98a48a52089e394824418820c2),(455,p 0x1964b52489a314824418820c2),(1363,p 0x5ad6)] ?_
  decide +kernel

theorem step44722 : Forces 13 101 9 [2,1,0,6,0,0,5,7,0,8,0,4] [] Required := by
  refine priced 9999 [(769,p 0x64c5a8c98940a49c9a241482c518828c2),(513,p 0x3262d45494a089a294824418820c2),(256,p 0xb5ac318c)] ?_
  decide +kernel

theorem step44723 : Forces 13 101 9 [2,1,0,6,0,0,5,7,0,0,8,4] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step19852 : Forces 13 101 8 [2,1,0,6,0,0,5,7,0,0,0,4] [] Required := by
  refine splitGap ?_ step44717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44718⟩, True.intro⟩, step44719⟩, step44720⟩, True.intro⟩, True.intro⟩, step44721⟩, step44722⟩, step44723⟩, True.intro⟩
  decide +kernel

theorem step19853 : Forces 13 101 8 [2,1,0,6,0,0,5,0,7,0,0,4] [] Required := by
  refine priced 9999 [(370,p 0xcb262925ca41c9a239482c518828c2),(371,p 0xcb2629254a41c99e39482c518828c2),(185,p 0xcb2629254a41c99e394824418820c2),(370,p 0xcb262924c941c89e314824418820c2)] ?_
  decide +kernel

theorem step44724 : Forces 13 101 9 [2,1,0,6,0,0,5,0,0,7,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c9a239482c518828c2),(1,p 0xc98b5194c941c89e314824418820c2),(1,p 0xc98b5134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step44725 : Forces 13 101 9 [2,1,8,6,0,0,5,0,0,7,0,4] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4d11ca40a51852882942),(1,p 0xc98b5194c941c89e3148),(1,p 0xc98b5134c841c79a2948)] ?_
  decide +kernel

theorem step44726 : Forces 13 101 9 [2,1,0,6,8,0,5,0,0,7,0,4] [] Required := by
  refine priced 51 [(3,p 0x64c5a8cae520e4c831441882c518828c2),(2,p 0x64c5a8caa4a0e44731439882c518828c2),(1,p 0x64c5a8caa4a0e447314398824418820c2)] ?_
  decide +kernel

theorem step44727 : Forces 13 101 9 [2,1,0,6,0,8,5,0,0,7,0,4] [] Required := by
  refine priced 6 [(1,p 0x64c5a8baa4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step92183 : Forces 13 101 10 [2,1,0,6,0,0,5,8,0,7,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step92184 : Forces 13 101 10 [2,1,9,6,0,0,5,8,0,7,0,4] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4d11ca40a51852882942),(1,p 0x64c5a8c92940949c89e3148),(1,p 0x3262d44c94a079a2948)] ?_
  decide +kernel

theorem step92185 : Forces 13 101 10 [2,1,0,6,9,0,5,8,0,7,0,4] [] Required := by
  refine priced 10005 [(152,p 0x3262d464c4a0524e4c8314418834618830c2),(606,p 0x3262d464c4a04a4e4c831439882c518828c2),(151,p 0x3262d464b4a04a4e4c831439882c518828c2),(152,p 0x3262d45ca4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step92186 : Forces 13 101 10 [2,1,0,6,0,9,5,8,0,7,0,4] [] Required := by
  refine priced 10002 [(833,p 0x19316a2e5250252722394824418820c2),(834,p 0x19316a2e525025271e314824418820c2)] ?_
  decide +kernel

theorem step92187 : Forces 13 101 10 [2,1,0,6,0,0,5,8,9,7,0,4] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step92188 : Forces 13 101 10 [2,1,0,6,0,0,5,8,0,7,9,4] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step44728 : Forces 13 101 9 [2,1,0,6,0,0,5,8,0,7,0,4] [] Required := by
  refine splitGap ?_ step92183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92184⟩, True.intro⟩, step92185⟩, step92186⟩, True.intro⟩, True.intro⟩, step92187⟩, True.intro⟩, step92188⟩, True.intro⟩
  decide +kernel

theorem step44729 : Forces 13 101 9 [2,1,0,6,0,0,5,0,8,7,0,4] [] Required := by
  refine priced 9997 [(370,p 0x64c5a862d264a41c99e39482c518828c2),(371,p 0x64c5a862d254a41c89e394824418820c2),(740,p 0x64c5a862d24c941c89e314824418820c2)] ?_
  decide +kernel

theorem step92189 : Forces 13 101 10 [2,1,0,6,0,0,5,0,0,7,8,4] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step92190 : Forces 13 101 10 [2,1,9,6,0,0,5,0,0,7,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step92191 : Forces 13 101 10 [2,1,0,6,9,0,5,0,0,7,8,4] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step155429 : Forces 13 101 11 [2,1,0,6,0,9,5,0,0,7,8,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step155430 : Forces 13 101 11 [2,1,10,6,0,9,5,0,0,7,8,4] [] Required := by
  refine collision 0 4 9 12 19 ?_
  decide +kernel

theorem step155431 : Forces 13 101 11 [2,1,0,6,10,9,5,0,0,7,8,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step155432 : Forces 13 101 11 [2,1,0,6,0,9,5,10,0,7,8,4] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step155433 : Forces 13 101 11 [2,1,0,6,0,9,5,0,10,7,8,4] [] Required := by
  refine priced 11 [(1,p 0x2a4a0e21061e394824418820c2),(1,p 0x264a0e21061e314824418818c2)] ?_
  decide +kernel

theorem step92192 : Forces 13 101 10 [2,1,0,6,0,9,5,0,0,7,8,4] [] Required := by
  refine splitGap ?_ step155429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155430⟩, True.intro⟩, step155431⟩, True.intro⟩, True.intro⟩, step155432⟩, step155433⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155434 : Forces 13 101 11 [2,1,0,6,0,0,5,9,0,7,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step155435 : Forces 13 101 11 [2,1,10,6,0,0,5,9,0,7,8,4] [] Required := by
  refine collision 0 4 9 12 19 ?_
  decide +kernel

theorem step155436 : Forces 13 101 11 [2,1,0,6,10,0,5,9,0,7,8,4] [] Required := by
  refine priced 9 [(1,p 0x64b4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step155437 : Forces 13 101 11 [2,1,0,6,0,10,5,9,0,7,8,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step155438 : Forces 13 101 11 [2,1,0,6,0,0,5,9,10,7,8,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step92193 : Forces 13 101 10 [2,1,0,6,0,0,5,9,0,7,8,4] [] Required := by
  refine splitGap ?_ step155434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155435⟩, True.intro⟩, step155436⟩, step155437⟩, True.intro⟩, True.intro⟩, step155438⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92194 : Forces 13 101 10 [2,1,0,6,0,0,5,0,9,7,8,4] [] Required := by
  refine priced 9999 [(345,p 0x5ca41c99e39482c518828c2),(345,p 0x5ca41c89e39482c518820c2),(689,p 0x54941c89e394824418820c2)] ?_
  decide +kernel

theorem step44730 : Forces 13 101 9 [2,1,0,6,0,0,5,0,0,7,8,4] [] Required := by
  refine splitGap ?_ step92189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92190⟩, True.intro⟩, step92191⟩, step92192⟩, True.intro⟩, step92193⟩, step92194⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19854 : Forces 13 101 8 [2,1,0,6,0,0,5,0,0,7,0,4] [] Required := by
  refine splitGap ?_ step44724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44725⟩, True.intro⟩, step44726⟩, step44727⟩, True.intro⟩, step44728⟩, step44729⟩, True.intro⟩, step44730⟩, True.intro⟩
  decide +kernel

theorem step44731 : Forces 13 101 9 [2,1,0,6,0,0,5,0,0,0,7,4] [8] Required := by
  refine priced 18 [(1,p 0x65964941c9a239482c518828c2),(1,p 0x6594c941c89e314824418820c2),(1,p 0x6534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step44732 : Forces 13 101 9 [2,1,8,6,0,0,5,0,0,0,7,4] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step44733 : Forces 13 101 9 [2,1,0,6,8,0,5,0,0,0,7,4] [] Required := by
  refine priced 17 [(1,p 0x32cae520e4c831439882c518828c2),(1,p 0x32caa4a0e44831439882c518820c2)] ?_
  decide +kernel

theorem step92195 : Forces 13 101 10 [2,1,0,6,0,8,5,0,0,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step92196 : Forces 13 101 10 [2,1,9,6,0,8,5,0,0,0,7,4] [] Required := by
  refine priced 18 [(1,p 0x1965925071283111ca40a51852882942),(1,p 0x32ca64a0e21061e3148),(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step92197 : Forces 13 101 10 [2,1,0,6,9,8,5,0,0,0,7,4] [] Required := by
  refine priced 33 [(1,p 0x196592d0714830941442083c718838c2),(1,p 0x6594c941c420c24418820c2),(2,p 0x6574c841c420c24418820c2),(5,p 0xaa64210)] ?_
  decide +kernel

theorem step155439 : Forces 13 101 11 [2,1,0,6,0,8,5,9,0,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step155440 : Forces 13 101 11 [2,1,10,6,0,8,5,9,0,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step155441 : Forces 13 101 11 [2,1,0,6,10,8,5,9,0,0,7,4] [] Required := by
  refine priced 9997 [(417,p 0x65931281693894984a4a34618830c2),(416,p 0x32c98940a49c4a4c34618830c2)] ?_
  decide +kernel

theorem step155442 : Forces 13 101 11 [2,1,0,6,0,8,5,9,10,0,7,4] [] Required := by
  refine priced 10000 [(95,p 0xc98a48c5205a8e29462649483c718838c2),(1048,p 0x32629229481e394824418820c2),(381,p 0x1929491e314824418820c2)] ?_
  decide +kernel

theorem step332806 : Forces 13 101 13 [2,1,0,6,0,8,5,9,0,10,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step332807 : Forces 13 101 13 [2,1,12,6,0,8,5,9,0,10,7,4] [] Required := by
  refine collision 0 4 9 12 21 ?_
  decide +kernel

theorem step332808 : Forces 13 101 13 [2,1,0,6,12,8,5,9,0,10,7,4] [] Required := by
  refine priced 9999 [(833,p 0xc96940a49c4a4c2c518828c2),(417,p 0x5494a04a4e24418820c2)] ?_
  decide +kernel

theorem step332809 : Forces 13 101 13 [2,1,0,6,0,8,5,9,12,10,7,4] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step237358 : Forces 13 101 12 [2,1,0,6,0,8,5,9,0,10,7,4] [] Required := by
  refine splitGap ?_ step332806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332807⟩, True.intro⟩, step332808⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332809⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155443 : Forces 13 101 11 [2,1,0,6,0,8,5,9,0,10,7,4] [] Required := by
  refine advance 10 12 ?_ step237358
  decide +kernel

theorem step92198 : Forces 13 101 10 [2,1,0,6,0,8,5,9,0,0,7,4] [] Required := by
  refine splitGap ?_ step155439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155440⟩, True.intro⟩, step155441⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155442⟩, step155443⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92199 : Forces 13 101 10 [2,1,0,6,0,8,5,0,9,0,7,4] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step155444 : Forces 13 101 11 [2,1,0,6,0,8,5,0,0,9,7,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step155445 : Forces 13 101 11 [2,1,10,6,0,8,5,0,0,9,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step155446 : Forces 13 101 11 [2,1,0,6,10,8,5,0,0,9,7,4] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step332810 : Forces 13 101 13 [2,1,0,6,0,8,5,10,0,9,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step332811 : Forces 13 101 13 [2,1,12,6,0,8,5,10,0,9,7,4] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step332812 : Forces 13 101 13 [2,1,0,6,12,8,5,10,0,9,7,4] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step332813 : Forces 13 101 13 [2,1,0,6,0,8,5,10,12,9,7,4] [] Required := by
  refine priced 10000 [(526,p 0x2241482c418820c2),(1053,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step237359 : Forces 13 101 12 [2,1,0,6,0,8,5,10,0,9,7,4] [] Required := by
  refine splitGap ?_ step332810 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332811⟩, True.intro⟩, step332812⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332813⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155447 : Forces 13 101 11 [2,1,0,6,0,8,5,10,0,9,7,4] [] Required := by
  refine advance 10 12 ?_ step237359
  decide +kernel

theorem step155448 : Forces 13 101 11 [2,1,0,6,0,8,5,0,10,9,7,4] [] Required := by
  refine priced 11 [(1,p 0x2a4a0e21061e394824418820c2),(1,p 0x264a0e21061e314824418818c2)] ?_
  decide +kernel

theorem step92200 : Forces 13 101 10 [2,1,0,6,0,8,5,0,0,9,7,4] [] Required := by
  refine splitGap ?_ step155444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155445⟩, True.intro⟩, step155446⟩, True.intro⟩, True.intro⟩, step155447⟩, step155448⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44734 : Forces 13 101 9 [2,1,0,6,0,8,5,0,0,0,7,4] [] Required := by
  refine splitGap ?_ step92195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92196⟩, True.intro⟩, step92197⟩, True.intro⟩, True.intro⟩, step92198⟩, step92199⟩, step92200⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92201 : Forces 13 101 10 [2,1,0,6,0,0,5,8,0,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step92202 : Forces 13 101 10 [2,1,9,6,0,0,5,8,0,0,7,4] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4d11ca40a51852882942),(1,p 0x32c92940949c89e3148),(1,p 0x194c94a079a2948)] ?_
  decide +kernel

theorem step92203 : Forces 13 101 10 [2,1,0,6,9,0,5,8,0,0,7,4] [] Required := by
  refine priced 10001 [(556,p 0x1964c4a0524e4c831441882c518828c2),(555,p 0x1964a4a04a4e44831439882c518828c2),(556,p 0x5294)] ?_
  decide +kernel

theorem step155449 : Forces 13 101 11 [2,1,0,6,0,9,5,8,0,0,7,4] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step155450 : Forces 13 101 11 [2,1,10,6,0,9,5,8,0,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step155451 : Forces 13 101 11 [2,1,0,6,10,9,5,8,0,0,7,4] [] Required := by
  refine priced 9997 [(417,p 0x65931281693894984a4a34618830c2),(416,p 0x32c98940a49c4a4c34618830c2)] ?_
  decide +kernel

theorem step155452 : Forces 13 101 11 [2,1,0,6,0,9,5,8,10,0,7,4] [] Required := by
  refine priced 10000 [(95,p 0xc98a48c5205a8e29462649483c718838c2),(1048,p 0x32629229481e394824418820c2),(381,p 0x1929491e314824418820c2)] ?_
  decide +kernel

theorem step332814 : Forces 13 101 13 [2,1,0,6,0,9,5,8,0,10,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step332815 : Forces 13 101 13 [2,1,12,6,0,9,5,8,0,10,7,4] [] Required := by
  refine collision 0 4 9 12 21 ?_
  decide +kernel

theorem step332816 : Forces 13 101 13 [2,1,0,6,12,9,5,8,0,10,7,4] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step332817 : Forces 13 101 13 [2,1,0,6,0,9,5,8,12,10,7,4] [] Required := by
  refine collision 5 8 8 10 22 ?_
  decide +kernel

theorem step237360 : Forces 13 101 12 [2,1,0,6,0,9,5,8,0,10,7,4] [] Required := by
  refine splitGap ?_ step332814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332815⟩, True.intro⟩, step332816⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332817⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155453 : Forces 13 101 11 [2,1,0,6,0,9,5,8,0,10,7,4] [] Required := by
  refine advance 10 12 ?_ step237360
  decide +kernel

theorem step92204 : Forces 13 101 10 [2,1,0,6,0,9,5,8,0,0,7,4] [] Required := by
  refine splitGap ?_ step155449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155450⟩, True.intro⟩, step155451⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155452⟩, step155453⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92205 : Forces 13 101 10 [2,1,0,6,0,0,5,8,9,0,7,4] [] Required := by
  refine priced 9998 [(79,p 0x19314918a40a51c9a2414834618830c2),(794,p 0x19314918a40a51c9a239482c518828c2),(317,p 0x64a52489a294824418820c2),(556,p 0x318c)] ?_
  decide +kernel

theorem step155454 : Forces 13 101 11 [2,1,0,6,0,0,5,8,0,9,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step155455 : Forces 13 101 11 [2,1,10,6,0,0,5,8,0,9,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step155456 : Forces 13 101 11 [2,1,0,6,10,0,5,8,0,9,7,4] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step332818 : Forces 13 101 13 [2,1,0,6,0,10,5,8,0,9,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step332819 : Forces 13 101 13 [2,1,12,6,0,10,5,8,0,9,7,4] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step429009 : Forces 13 101 15 [2,1,0,6,12,10,5,8,0,9,7,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step429010 : Forces 13 101 15 [2,1,14,6,12,10,5,8,0,9,7,4] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step429011 : Forces 13 101 15 [2,1,0,6,12,10,5,8,14,9,7,4] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step395822 : Forces 13 101 14 [2,1,0,6,12,10,5,8,0,9,7,4] [] Required := by
  refine splitGap ?_ step429009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step429010⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step429011⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step332820 : Forces 13 101 13 [2,1,0,6,12,10,5,8,0,9,7,4] [] Required := by
  refine advance 6 8 ?_ step395822
  decide +kernel

theorem step332821 : Forces 13 101 13 [2,1,0,6,0,10,5,8,12,9,7,4] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step237361 : Forces 13 101 12 [2,1,0,6,0,10,5,8,0,9,7,4] [] Required := by
  refine splitGap ?_ step332818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332819⟩, True.intro⟩, step332820⟩, True.intro⟩, True.intro⟩, True.intro⟩, step332821⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155457 : Forces 13 101 11 [2,1,0,6,0,10,5,8,0,9,7,4] [] Required := by
  refine advance 10 12 ?_ step237361
  decide +kernel

theorem step155458 : Forces 13 101 11 [2,1,0,6,0,0,5,8,10,9,7,4] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step92206 : Forces 13 101 10 [2,1,0,6,0,0,5,8,0,9,7,4] [] Required := by
  refine splitGap ?_ step155454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155455⟩, True.intro⟩, step155456⟩, step155457⟩, True.intro⟩, True.intro⟩, step155458⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step44735 : Forces 13 101 9 [2,1,0,6,0,0,5,8,0,0,7,4] [] Required := by
  refine splitGap ?_ step92201 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92202⟩, True.intro⟩, step92203⟩, step92204⟩, True.intro⟩, True.intro⟩, step92205⟩, step92206⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92207 : Forces 13 101 10 [2,1,0,6,0,0,5,0,8,0,7,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step92208 : Forces 13 101 10 [2,1,9,6,0,0,5,0,8,0,7,4] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step92209 : Forces 13 101 10 [2,1,0,6,9,0,5,0,8,0,7,4] [] Required := by
  refine priced 10001 [(769,p 0x1931492e520e4c831439882c518828c2),(385,p 0x1931492a4a0e44731439882c518820c2),(384,p 0xa528318c)] ?_
  decide +kernel

theorem step92210 : Forces 13 101 10 [2,1,0,6,0,9,5,0,8,0,7,4] [] Required := by
  refine priced 9997 [(370,p 0x1931492a4a0e25062239482c518828c2),(741,p 0x1931492a4a0e25061e394824418820c2),(370,p 0x193149264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step92211 : Forces 13 101 10 [2,1,0,6,0,0,5,9,8,0,7,4] [] Required := by
  refine priced 9998 [(79,p 0x19314918a40a51c9a2414834618830c2),(794,p 0x19314918a40a51c9a239482c518828c2),(317,p 0x64a52489a294824418820c2),(556,p 0x318c)] ?_
  decide +kernel

theorem step92212 : Forces 13 101 10 [2,1,0,6,0,0,5,0,8,9,7,4] [] Required := by
  refine priced 9999 [(345,p 0x5ca41c99e39482c518828c2),(345,p 0x5ca41c89e39482c518820c2),(689,p 0x54941c89e394824418820c2)] ?_
  decide +kernel

theorem step44736 : Forces 13 101 9 [2,1,0,6,0,0,5,0,8,0,7,4] [] Required := by
  refine splitGap ?_ step92207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92208⟩, True.intro⟩, step92209⟩, step92210⟩, True.intro⟩, step92211⟩, True.intro⟩, step92212⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92213 : Forces 13 101 10 [2,1,0,6,0,0,5,0,0,8,7,4] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step92214 : Forces 13 101 10 [2,1,9,6,0,0,5,0,0,8,7,4] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step92215 : Forces 13 101 10 [2,1,0,6,9,0,5,0,0,8,7,4] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step155459 : Forces 13 101 11 [2,1,0,6,0,9,5,0,0,8,7,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step155460 : Forces 13 101 11 [2,1,10,6,0,9,5,0,0,8,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step155461 : Forces 13 101 11 [2,1,0,6,10,9,5,0,0,8,7,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step155462 : Forces 13 101 11 [2,1,0,6,0,9,5,10,0,8,7,4] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step155463 : Forces 13 101 11 [2,1,0,6,0,9,5,0,10,8,7,4] [] Required := by
  refine priced 11 [(1,p 0x2a4a0e21061e394824418820c2),(1,p 0x264a0e21061e314824418818c2)] ?_
  decide +kernel

theorem step92216 : Forces 13 101 10 [2,1,0,6,0,9,5,0,0,8,7,4] [] Required := by
  refine splitGap ?_ step155459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155460⟩, True.intro⟩, step155461⟩, True.intro⟩, True.intro⟩, step155462⟩, step155463⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155464 : Forces 13 101 11 [2,1,0,6,0,0,5,9,0,8,7,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step155465 : Forces 13 101 11 [2,1,10,6,0,0,5,9,0,8,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step332822 : Forces 13 101 13 [2,1,0,6,10,0,5,9,0,8,7,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step332823 : Forces 13 101 13 [2,1,12,6,10,0,5,9,0,8,7,4] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step395823 : Forces 13 101 14 [2,1,0,6,10,12,5,9,0,8,7,4] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step395824 : Forces 13 101 14 [2,1,13,6,10,12,5,9,0,8,7,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step395825 : Forces 13 101 14 [2,1,0,6,10,12,5,9,13,8,7,4] [] Required := by
  refine collision 3 6 8 11 28 ?_
  decide +kernel

theorem step332824 : Forces 13 101 13 [2,1,0,6,10,12,5,9,0,8,7,4] [] Required := by
  refine splitGap ?_ step395823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step395824⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step395825⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step332825 : Forces 13 101 13 [2,1,0,6,10,0,5,9,12,8,7,4] [] Required := by
  refine priced 9999 [(667,p 0x4c831439882c518828c2),(666,p 0x447314318824418820c2)] ?_
  decide +kernel

theorem step237362 : Forces 13 101 12 [2,1,0,6,10,0,5,9,0,8,7,4] [] Required := by
  refine splitGap ?_ step332822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step332823⟩, True.intro⟩, True.intro⟩, step332824⟩, True.intro⟩, True.intro⟩, step332825⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155466 : Forces 13 101 11 [2,1,0,6,10,0,5,9,0,8,7,4] [] Required := by
  refine advance 10 12 ?_ step237362
  decide +kernel

theorem step155467 : Forces 13 101 11 [2,1,0,6,0,10,5,9,0,8,7,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step155468 : Forces 13 101 11 [2,1,0,6,0,0,5,9,10,8,7,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step92217 : Forces 13 101 10 [2,1,0,6,0,0,5,9,0,8,7,4] [] Required := by
  refine splitGap ?_ step155464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155465⟩, True.intro⟩, step155466⟩, step155467⟩, True.intro⟩, True.intro⟩, step155468⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92218 : Forces 13 101 10 [2,1,0,6,0,0,5,0,9,8,7,4] [] Required := by
  refine priced 9999 [(345,p 0x5ca41c99e39482c518828c2),(345,p 0x5ca41c89e39482c518820c2),(689,p 0x54941c89e394824418820c2)] ?_
  decide +kernel

theorem step44737 : Forces 13 101 9 [2,1,0,6,0,0,5,0,0,8,7,4] [] Required := by
  refine splitGap ?_ step92213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step92214⟩, True.intro⟩, step92215⟩, step92216⟩, True.intro⟩, step92217⟩, step92218⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step19855 : Forces 13 101 8 [2,1,0,6,0,0,5,0,0,0,7,4] [] Required := by
  refine splitGap ?_ step44731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step44732⟩, True.intro⟩, step44733⟩, step44734⟩, True.intro⟩, step44735⟩, step44736⟩, step44737⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9004 : Forces 13 101 7 [2,1,0,6,0,0,5,0,0,0,0,4] [] Required := by
  refine splitGap ?_ step19848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step19849⟩, True.intro⟩, step19850⟩, step19851⟩, True.intro⟩, step19852⟩, step19853⟩, step19854⟩, step19855⟩, True.intro⟩
  decide +kernel

end Pure13L101
