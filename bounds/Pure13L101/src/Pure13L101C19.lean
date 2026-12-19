import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step10333 : Forces 13 101 8 [1,2,0,0,0,0,4,0,0,6,0,5] [7] Required := by
  refine priced 18 [(1,p 0x19316a32c92839344f2c518828c2),(1,p 0x19316a3299283913cd24418820c2),(1,p 0x19316a26990838f34b1c318818c2)] ?_
  decide +kernel

theorem step10334 : Forces 13 101 8 [1,2,7,0,0,0,4,0,0,6,0,5] [] Required := by
  refine priced 10001 [(741,p 0xc98b51954a41c8a268a41852082902),(370,p 0xc98b51754941c89e58841842082102),(926,p 0xc98b51544841c79a2108)] ?_
  decide +kernel

theorem step21997 : Forces 13 101 9 [1,2,0,7,0,0,4,0,0,6,0,5] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c9a239482c518828c2),(1,p 0xc98b5194c941c89e314824418820c2),(1,p 0xc98b5134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step21998 : Forces 13 101 9 [1,2,8,7,0,0,4,0,0,6,0,5] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4d11ca40a51852882942),(1,p 0xc98b5194c941c89e3148),(1,p 0xc98b5134c841c79a2948)] ?_
  decide +kernel

theorem step21999 : Forces 13 101 9 [1,2,0,7,8,0,4,0,0,6,0,5] [] Required := by
  refine priced 10003 [(167,p 0x64c5a8cb2620e54931441883c718838c2),(333,p 0x64c5a8cb2520e4c831439882c518828c2),(167,p 0x64c5a8caa520e44831439882c518828c2),(333,p 0x64c5a8caa4a0e44831439882c518828c2)] ?_
  decide +kernel

theorem step22000 : Forces 13 101 9 [1,2,0,7,0,8,4,0,0,6,0,5] [] Required := by
  refine priced 6 [(1,p 0x64c5a8baa4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step22001 : Forces 13 101 9 [1,2,0,7,0,0,4,8,0,6,0,5] [] Required := by
  refine priced 33 [(3,p 0x64c5a8c96940a49c9a239482c518828c2),(1,p 0x3262d45494a089a294824418820c2),(2,p 0xb5ac318c)] ?_
  decide +kernel

theorem step22002 : Forces 13 101 9 [1,2,0,7,0,0,4,0,8,6,0,5] [] Required := by
  refine priced 10001 [(556,p 0x64c5a862d264b41c99e39482c518828c2),(555,p 0x64c5a862d254a41c89e39482c518828c2)] ?_
  decide +kernel

theorem step49691 : Forces 13 101 10 [1,2,0,7,0,0,4,0,0,6,8,5] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step49692 : Forces 13 101 10 [1,2,9,7,0,0,4,0,0,6,8,5] [] Required := by
  refine collision 0 4 9 12 19 ?_
  decide +kernel

theorem step49693 : Forces 13 101 10 [1,2,0,7,9,0,4,0,0,6,8,5] [] Required := by
  refine priced 9 [(1,p 0xcae520e44831439882c518828c2)] ?_
  decide +kernel

theorem step49694 : Forces 13 101 10 [1,2,0,7,0,9,4,0,0,6,8,5] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step49695 : Forces 13 101 10 [1,2,0,7,0,0,4,9,0,6,8,5] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step49696 : Forces 13 101 10 [1,2,0,7,0,0,4,0,9,6,8,5] [] Required := by
  refine priced 10003 [(714,p 0x5ca41c89e39482c518820c2),(715,p 0x54941c89e394824418820c2)] ?_
  decide +kernel

theorem step22003 : Forces 13 101 9 [1,2,0,7,0,0,4,0,0,6,8,5] [] Required := by
  refine splitGap ?_ step49691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49692⟩, True.intro⟩, step49693⟩, step49694⟩, True.intro⟩, step49695⟩, step49696⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10335 : Forces 13 101 8 [1,2,0,7,0,0,4,0,0,6,0,5] [] Required := by
  refine splitGap ?_ step21997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21998⟩, True.intro⟩, step21999⟩, step22000⟩, True.intro⟩, step22001⟩, step22002⟩, True.intro⟩, step22003⟩, True.intro⟩
  decide +kernel

theorem step22004 : Forces 13 101 9 [1,2,0,0,7,0,4,0,0,6,0,5] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c990628f2c518828c2),(1,p 0xc98b5194c941c88e628d24418820c2),(1,p 0xc98b5134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step22005 : Forces 13 101 9 [1,2,8,0,7,0,4,0,0,6,0,5] [] Required := by
  refine priced 9998 [(217,p 0x64c5a8cae520e44831478a41852082902),(544,p 0x64c5a8caa520e44831478a41852082902),(217,p 0x64c5a8caa520e44831458a41852082902),(652,p 0x64c5a8aa6420e3c73142108)] ?_
  decide +kernel

theorem step22006 : Forces 13 101 9 [1,2,0,8,7,0,4,0,0,6,0,5] [] Required := by
  refine priced 10003 [(167,p 0x64c5a8cb2620e54931441883c718838c2),(333,p 0x64c5a8cb2520e4c831439882c518828c2),(167,p 0x64c5a8caa520e44831439882c518828c2),(333,p 0x64c5a8caa4a0e44831439882c518828c2)] ?_
  decide +kernel

theorem step22007 : Forces 13 101 9 [1,2,0,0,7,8,4,0,0,6,0,5] [] Required := by
  refine priced 10006 [(417,p 0x64c5a8cb2620e2d061482913c718838c2),(1250,p 0x19316a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step22008 : Forces 13 101 9 [1,2,0,0,7,0,4,8,0,6,0,5] [] Required := by
  refine priced 10002 [(180,p 0x64c5a8c98940b49c990628f2c518828c2),(721,p 0x64c5a8c96940a49c890628f2c518828c2),(360,p 0x3262d45494a088e628b1c318818c2),(271,p 0xc98b5094a478c62891c318818c2)] ?_
  decide +kernel

theorem step22009 : Forces 13 101 9 [1,2,0,0,7,0,4,0,8,6,0,5] [] Required := by
  refine priced 10001 [(833,p 0x64c5a862d25ca41c890628f2c518828c2),(834,p 0x64c5a85ad24c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step49697 : Forces 13 101 10 [1,2,0,0,7,0,4,0,0,6,8,5] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step49698 : Forces 13 101 10 [1,2,9,0,7,0,4,0,0,6,8,5] [] Required := by
  refine priced 10 [(1,p 0xcaa520e44831468a41852082902),(1,p 0xaa2420e3c63142108)] ?_
  decide +kernel

theorem step49699 : Forces 13 101 10 [1,2,0,9,7,0,4,0,0,6,8,5] [] Required := by
  refine priced 10000 [(476,p 0xcae520e4c831439882c518828c2),(476,p 0xcae520e44831439882c518828c2),(477,p 0x55121071e398a1c318818c2)] ?_
  decide +kernel

theorem step49700 : Forces 13 101 10 [1,2,0,0,7,9,4,0,0,6,8,5] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step49701 : Forces 13 101 10 [1,2,0,0,7,0,4,9,0,6,8,5] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step49702 : Forces 13 101 10 [1,2,0,0,7,0,4,0,9,6,8,5] [] Required := by
  refine priced 10000 [(686,p 0x5ca41c990628f2c518828c2),(98,p 0x54941c88e628f2c518828c2),(196,p 0x4c941c78e628b24418820c2),(589,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step22010 : Forces 13 101 9 [1,2,0,0,7,0,4,0,0,6,8,5] [] Required := by
  refine splitGap ?_ step49697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49698⟩, step49699⟩, True.intro⟩, step49700⟩, True.intro⟩, step49701⟩, step49702⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10336 : Forces 13 101 8 [1,2,0,0,7,0,4,0,0,6,0,5] [] Required := by
  refine splitGap ?_ step22004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22005⟩, step22006⟩, True.intro⟩, step22007⟩, True.intro⟩, step22008⟩, step22009⟩, True.intro⟩, step22010⟩, True.intro⟩
  decide +kernel

theorem step22011 : Forces 13 101 9 [1,2,0,0,0,7,4,0,0,6,0,5] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c4a0c44f2c518828c2),(1,p 0xc98b5194c941c420c3cd24418820c2),(1,p 0x64c5a89a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step22012 : Forces 13 101 9 [1,2,8,0,0,7,4,0,0,6,0,5] [] Required := by
  refine collision 0 3 5 7 11 ?_
  decide +kernel

theorem step22013 : Forces 13 101 9 [1,2,0,8,0,7,4,0,0,6,0,5] [] Required := by
  refine priced 6 [(1,p 0x64c5a8baa4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step22014 : Forces 13 101 9 [1,2,0,0,8,7,4,0,0,6,0,5] [] Required := by
  refine priced 10006 [(417,p 0x64c5a8cb2620e2d061482913c718838c2),(1250,p 0x19316a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step22015 : Forces 13 101 9 [1,2,0,0,0,7,4,8,0,6,0,5] [] Required := by
  refine priced 6 [(1,p 0x3262d45ca4a04a4e44d24418820c2)] ?_
  decide +kernel

theorem step22016 : Forces 13 101 9 [1,2,0,0,0,7,4,0,8,6,0,5] [] Required := by
  refine priced 10004 [(167,p 0x64c5a862d264c41c5a0c5513c718838c2),(1000,p 0x64c5a862d254941c420c3cd24418820c2),(166,p 0x64c5a862d24c941c420c3cd24418820c2),(167,p 0x64c5a842103c91c318818c2),(500,p 0xb5ac294a)] ?_
  decide +kernel

theorem step49703 : Forces 13 101 10 [1,2,0,0,0,7,4,0,0,6,8,5] [9] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c44f2c518828c2),(1,p 0x194c941c420c3cd24418820c2),(1,p 0x9a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step49704 : Forces 13 101 10 [1,2,9,0,0,7,4,0,0,6,8,5] [] Required := by
  refine collision 1 3 5 7 11 ?_
  decide +kernel

theorem step100313 : Forces 13 101 11 [1,2,0,9,0,7,4,0,0,6,8,5] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step100314 : Forces 13 101 11 [1,2,10,9,0,7,4,0,0,6,8,5] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step100315 : Forces 13 101 11 [1,2,0,9,10,7,4,0,0,6,8,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step100316 : Forces 13 101 11 [1,2,0,9,0,7,4,10,0,6,8,5] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step100317 : Forces 13 101 11 [1,2,0,9,0,7,4,0,10,6,8,5] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step49705 : Forces 13 101 10 [1,2,0,9,0,7,4,0,0,6,8,5] [] Required := by
  refine splitGap ?_ step100313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100314⟩, True.intro⟩, step100315⟩, True.intro⟩, True.intro⟩, step100316⟩, step100317⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49706 : Forces 13 101 10 [1,2,0,0,9,7,4,0,0,6,8,5] [] Required := by
  refine priced 10000 [(3333,p 0x2a890838b1c318818c2),(3334,p 0x4c84202108)] ?_
  decide +kernel

theorem step49707 : Forces 13 101 10 [1,2,0,0,0,7,4,9,0,6,8,5] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step49708 : Forces 13 101 10 [1,2,0,0,0,7,4,0,9,6,8,5] [] Required := by
  refine priced 9999 [(370,p 0x54941c4a0c44f24418820c2),(1111,p 0x4c941c420c3cd24418820c2),(371,p 0x4c841c420c3cb1c318818c2),(370,p 0x294a)] ?_
  decide +kernel

theorem step22017 : Forces 13 101 9 [1,2,0,0,0,7,4,0,0,6,8,5] [] Required := by
  refine splitGap ?_ step49703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49704⟩, step49705⟩, step49706⟩, True.intro⟩, True.intro⟩, step49707⟩, step49708⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10337 : Forces 13 101 8 [1,2,0,0,0,7,4,0,0,6,0,5] [] Required := by
  refine splitGap ?_ step22011 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22012⟩, step22013⟩, step22014⟩, True.intro⟩, True.intro⟩, step22015⟩, step22016⟩, True.intro⟩, step22017⟩, True.intro⟩
  decide +kernel

theorem step22018 : Forces 13 101 9 [1,2,0,0,0,0,4,7,0,6,0,5] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312812939344f2c518828c2),(1,p 0xc98b51925281293913cd24418820c2),(1,p 0x64c5a8992940f34b1c318818c2)] ?_
  decide +kernel

theorem step22019 : Forces 13 101 9 [1,2,8,0,0,0,4,7,0,6,0,5] [] Required := by
  refine collision 0 3 6 8 11 ?_
  decide +kernel

theorem step22020 : Forces 13 101 9 [1,2,0,8,0,0,4,7,0,6,0,5] [] Required := by
  refine priced 33 [(3,p 0x64c5a8c96940a49c9a239482c518828c2),(1,p 0x3262d45494a089a294824418820c2),(2,p 0xb5ac318c)] ?_
  decide +kernel

theorem step22021 : Forces 13 101 9 [1,2,0,0,8,0,4,7,0,6,0,5] [] Required := by
  refine priced 33 [(2,p 0x64c5a8c96940a49c990628f2c518828c2),(1,p 0x64c5a8c96940a49c890628f2c518828c2),(1,p 0x3262d45494a088e628b1c318818c2),(1,p 0x325ad425290e63091c318818c2)] ?_
  decide +kernel

theorem step22022 : Forces 13 101 9 [1,2,0,0,0,8,4,7,0,6,0,5] [] Required := by
  refine priced 6 [(1,p 0x3262d45ca4a04a4e44d24418820c2)] ?_
  decide +kernel

theorem step22023 : Forces 13 101 9 [1,2,0,0,0,0,4,7,8,6,0,5] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41344f2c518828c2),(1,p 0x19316a18b4913cd24418820c2),(1,p 0xc98b50f34b1c318818c2)] ?_
  decide +kernel

theorem step49709 : Forces 13 101 10 [1,2,0,0,0,0,4,7,0,6,8,5] [9] Required := by
  refine priced 18 [(1,p 0x19312812939344f2c518828c2),(1,p 0x1925281293913cd24418820c2),(1,p 0x992940f34b1c318818c2)] ?_
  decide +kernel

theorem step49710 : Forces 13 101 10 [1,2,9,0,0,0,4,7,0,6,8,5] [] Required := by
  refine collision 1 3 6 8 11 ?_
  decide +kernel

theorem step100318 : Forces 13 101 11 [1,2,0,9,0,0,4,7,0,6,8,5] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step100319 : Forces 13 101 11 [1,2,10,9,0,0,4,7,0,6,8,5] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step100320 : Forces 13 101 11 [1,2,0,9,10,0,4,7,0,6,8,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step100321 : Forces 13 101 11 [1,2,0,9,0,10,4,7,0,6,8,5] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step100322 : Forces 13 101 11 [1,2,0,9,0,0,4,7,10,6,8,5] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step49711 : Forces 13 101 10 [1,2,0,9,0,0,4,7,0,6,8,5] [] Required := by
  refine splitGap ?_ step100318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100319⟩, True.intro⟩, step100320⟩, step100321⟩, True.intro⟩, True.intro⟩, step100322⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100323 : Forces 13 101 11 [1,2,0,0,9,0,4,7,0,6,8,5] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step100324 : Forces 13 101 11 [1,2,10,0,9,0,4,7,0,6,8,5] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step100325 : Forces 13 101 11 [1,2,0,10,9,0,4,7,0,6,8,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step100326 : Forces 13 101 11 [1,2,0,0,9,10,4,7,0,6,8,5] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step100327 : Forces 13 101 11 [1,2,0,0,9,0,4,7,10,6,8,5] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step49712 : Forces 13 101 10 [1,2,0,0,9,0,4,7,0,6,8,5] [] Required := by
  refine splitGap ?_ step100323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100324⟩, step100325⟩, True.intro⟩, step100326⟩, True.intro⟩, True.intro⟩, step100327⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49713 : Forces 13 101 10 [1,2,0,0,0,9,4,7,0,6,8,5] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step49714 : Forces 13 101 10 [1,2,0,0,0,0,4,7,9,6,8,5] [] Required := by
  refine priced 18 [(1,p 0x1344f2c518828c2),(1,p 0x113cd24418820c2),(1,p 0xf34b1c318818c2)] ?_
  decide +kernel

theorem step22024 : Forces 13 101 9 [1,2,0,0,0,0,4,7,0,6,8,5] [] Required := by
  refine splitGap ?_ step49709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49710⟩, step49711⟩, step49712⟩, step49713⟩, True.intro⟩, True.intro⟩, step49714⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10338 : Forces 13 101 8 [1,2,0,0,0,0,4,7,0,6,0,5] [] Required := by
  refine splitGap ?_ step22018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22019⟩, step22020⟩, step22021⟩, step22022⟩, True.intro⟩, True.intro⟩, step22023⟩, True.intro⟩, step22024⟩, True.intro⟩
  decide +kernel

theorem step10339 : Forces 13 101 8 [1,2,0,0,0,0,4,0,7,6,0,5] [] Required := by
  refine priced 10000 [(115,p 0xc98b50c5a4b94839344f2c518828c2),(230,p 0xc98b50c5a4a94839344f2c518828c2),(115,p 0xc98b50c5a4a9483913cd2c518828c2),(115,p 0xc98b50c5a4a9483913cd24418820c2),(345,p 0xc98b50c5a4a9283913cd24418820c2),(344,p 0xc98b50c5a499283913cd24418820c2),(345,p 0xc98b50c5a4992838f3cb1c318818c2),(230,p 0xb5ac294a)] ?_
  decide +kernel

theorem step22025 : Forces 13 101 9 [1,2,0,0,0,0,4,0,0,6,7,5] [8] Required := by
  refine priced 18 [(1,p 0x32c92839344f2c518828c2),(1,p 0x3299283913cd24418820c2),(1,p 0x26990838f34b1c318818c2)] ?_
  decide +kernel

theorem step22026 : Forces 13 101 9 [1,2,8,0,0,0,4,0,0,6,7,5] [] Required := by
  refine priced 10002 [(1429,p 0x194c941c89e68841842082102),(1428,p 0x1344841c6962108)] ?_
  decide +kernel

theorem step49715 : Forces 13 101 10 [1,2,0,8,0,0,4,0,0,6,7,5] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step49716 : Forces 13 101 10 [1,2,9,8,0,0,4,0,0,6,7,5] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step100328 : Forces 13 101 11 [1,2,0,8,9,0,4,0,0,6,7,5] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step100329 : Forces 13 101 11 [1,2,10,8,9,0,4,0,0,6,7,5] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step165782 : Forces 13 101 12 [1,2,0,8,9,10,4,0,0,6,7,5] [11] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step165783 : Forces 13 101 12 [1,2,11,8,9,10,4,0,0,6,7,5] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step444530 : Forces 13 101 17 [1,2,0,8,9,10,4,11,0,6,7,5] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step444531 : Forces 13 101 17 [1,2,16,8,9,10,4,11,0,6,7,5] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step444532 : Forces 13 101 17 [1,2,0,8,9,10,4,11,16,6,7,5] [] Required := by
  refine collision 4 8 8 12 34 ?_
  decide +kernel

theorem step432157 : Forces 13 101 16 [1,2,0,8,9,10,4,11,0,6,7,5] [] Required := by
  refine splitGap ?_ step444530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step444531⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444532⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step403937 : Forces 13 101 15 [1,2,0,8,9,10,4,11,0,6,7,5] [] Required := by
  refine advance 6 8 ?_ step432157
  decide +kernel

theorem step349068 : Forces 13 101 14 [1,2,0,8,9,10,4,11,0,6,7,5] [] Required := by
  refine advance 5 7 ?_ step403937
  decide +kernel

theorem step253145 : Forces 13 101 13 [1,2,0,8,9,10,4,11,0,6,7,5] [] Required := by
  refine advance 9 11 ?_ step349068
  decide +kernel

theorem step165784 : Forces 13 101 12 [1,2,0,8,9,10,4,11,0,6,7,5] [] Required := by
  refine advance 10 12 ?_ step253145
  decide +kernel

theorem step165785 : Forces 13 101 12 [1,2,0,8,9,10,4,0,11,6,7,5] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step100330 : Forces 13 101 11 [1,2,0,8,9,10,4,0,0,6,7,5] [] Required := by
  refine splitGap ?_ step165782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165783⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step165784⟩, step165785⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165786 : Forces 13 101 12 [1,2,0,8,9,0,4,10,0,6,7,5] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step165787 : Forces 13 101 12 [1,2,11,8,9,0,4,10,0,6,7,5] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step444533 : Forces 13 101 17 [1,2,0,8,9,11,4,10,0,6,7,5] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step444534 : Forces 13 101 17 [1,2,16,8,9,11,4,10,0,6,7,5] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step444535 : Forces 13 101 17 [1,2,0,8,9,11,4,10,16,6,7,5] [] Required := by
  refine collision 4 8 8 12 34 ?_
  decide +kernel

theorem step432158 : Forces 13 101 16 [1,2,0,8,9,11,4,10,0,6,7,5] [] Required := by
  refine splitGap ?_ step444533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step444534⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444535⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step403938 : Forces 13 101 15 [1,2,0,8,9,11,4,10,0,6,7,5] [] Required := by
  refine advance 5 7 ?_ step432158
  decide +kernel

theorem step349069 : Forces 13 101 14 [1,2,0,8,9,11,4,10,0,6,7,5] [] Required := by
  refine advance 6 8 ?_ step403938
  decide +kernel

theorem step253146 : Forces 13 101 13 [1,2,0,8,9,11,4,10,0,6,7,5] [] Required := by
  refine advance 9 11 ?_ step349069
  decide +kernel

theorem step165788 : Forces 13 101 12 [1,2,0,8,9,11,4,10,0,6,7,5] [] Required := by
  refine advance 10 12 ?_ step253146
  decide +kernel

theorem step165789 : Forces 13 101 12 [1,2,0,8,9,0,4,10,11,6,7,5] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step100331 : Forces 13 101 11 [1,2,0,8,9,0,4,10,0,6,7,5] [] Required := by
  refine splitGap ?_ step165786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165787⟩, True.intro⟩, True.intro⟩, step165788⟩, True.intro⟩, True.intro⟩, step165789⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100332 : Forces 13 101 11 [1,2,0,8,9,0,4,0,10,6,7,5] [] Required := by
  refine priced 9999 [(667,p 0x2e520e44731439882c518828c2),(666,p 0x2a520e447314398824418820c2)] ?_
  decide +kernel

theorem step49717 : Forces 13 101 10 [1,2,0,8,9,0,4,0,0,6,7,5] [] Required := by
  refine splitGap ?_ step100328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100329⟩, True.intro⟩, True.intro⟩, step100330⟩, True.intro⟩, step100331⟩, step100332⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49718 : Forces 13 101 10 [1,2,0,8,0,9,4,0,0,6,7,5] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step49719 : Forces 13 101 10 [1,2,0,8,0,0,4,9,0,6,7,5] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step49720 : Forces 13 101 10 [1,2,0,8,0,0,4,0,9,6,7,5] [] Required := by
  refine priced 10003 [(714,p 0x5ca41c89e39482c518820c2),(715,p 0x54941c89e394824418820c2)] ?_
  decide +kernel

theorem step22027 : Forces 13 101 9 [1,2,0,8,0,0,4,0,0,6,7,5] [] Required := by
  refine splitGap ?_ step49715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49716⟩, True.intro⟩, step49717⟩, step49718⟩, True.intro⟩, step49719⟩, step49720⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49721 : Forces 13 101 10 [1,2,0,0,8,0,4,0,0,6,7,5] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step49722 : Forces 13 101 10 [1,2,9,0,8,0,4,0,0,6,7,5] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step100333 : Forces 13 101 11 [1,2,0,9,8,0,4,0,0,6,7,5] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step100334 : Forces 13 101 11 [1,2,10,9,8,0,4,0,0,6,7,5] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step100335 : Forces 13 101 11 [1,2,0,9,8,10,4,0,0,6,7,5] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step165790 : Forces 13 101 12 [1,2,0,9,8,0,4,10,0,6,7,5] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step165791 : Forces 13 101 12 [1,2,11,9,8,0,4,10,0,6,7,5] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step444536 : Forces 13 101 17 [1,2,0,9,8,11,4,10,0,6,7,5] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step444537 : Forces 13 101 17 [1,2,16,9,8,11,4,10,0,6,7,5] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step444538 : Forces 13 101 17 [1,2,0,9,8,11,4,10,16,6,7,5] [] Required := by
  refine collision 3 7 7 10 32 ?_
  decide +kernel

theorem step432159 : Forces 13 101 16 [1,2,0,9,8,11,4,10,0,6,7,5] [] Required := by
  refine splitGap ?_ step444536 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step444537⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444538⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step403939 : Forces 13 101 15 [1,2,0,9,8,11,4,10,0,6,7,5] [] Required := by
  refine advance 5 7 ?_ step432159
  decide +kernel

theorem step349070 : Forces 13 101 14 [1,2,0,9,8,11,4,10,0,6,7,5] [] Required := by
  refine advance 6 8 ?_ step403939
  decide +kernel

theorem step253147 : Forces 13 101 13 [1,2,0,9,8,11,4,10,0,6,7,5] [] Required := by
  refine advance 9 11 ?_ step349070
  decide +kernel

theorem step165792 : Forces 13 101 12 [1,2,0,9,8,11,4,10,0,6,7,5] [] Required := by
  refine advance 10 12 ?_ step253147
  decide +kernel

theorem step165793 : Forces 13 101 12 [1,2,0,9,8,0,4,10,11,6,7,5] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step100336 : Forces 13 101 11 [1,2,0,9,8,0,4,10,0,6,7,5] [] Required := by
  refine splitGap ?_ step165790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165791⟩, True.intro⟩, True.intro⟩, step165792⟩, True.intro⟩, True.intro⟩, step165793⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100337 : Forces 13 101 11 [1,2,0,9,8,0,4,0,10,6,7,5] [] Required := by
  refine priced 10003 [(476,p 0x2a520e44731439882c518828c2),(953,p 0x2a520e447314398824418820c2)] ?_
  decide +kernel

theorem step49723 : Forces 13 101 10 [1,2,0,9,8,0,4,0,0,6,7,5] [] Required := by
  refine splitGap ?_ step100333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100334⟩, True.intro⟩, True.intro⟩, step100335⟩, True.intro⟩, step100336⟩, step100337⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49724 : Forces 13 101 10 [1,2,0,0,8,9,4,0,0,6,7,5] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step49725 : Forces 13 101 10 [1,2,0,0,8,0,4,9,0,6,7,5] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step49726 : Forces 13 101 10 [1,2,0,0,8,0,4,0,9,6,7,5] [] Required := by
  refine priced 10002 [(111,p 0x64b41c990628f2c518828c2),(556,p 0x5ca41c88e628f2c518828c2),(222,p 0x54a41c88e628f24418820c2),(889,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step22028 : Forces 13 101 9 [1,2,0,0,8,0,4,0,0,6,7,5] [] Required := by
  refine splitGap ?_ step49721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49722⟩, step49723⟩, True.intro⟩, step49724⟩, True.intro⟩, step49725⟩, step49726⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22029 : Forces 13 101 9 [1,2,0,0,0,8,4,0,0,6,7,5] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step22030 : Forces 13 101 9 [1,2,0,0,0,0,4,8,0,6,7,5] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step22031 : Forces 13 101 9 [1,2,0,0,0,0,4,0,8,6,7,5] [] Required := by
  refine priced 6 [(1,p 0xa9283913cd24418820c2)] ?_
  decide +kernel

theorem step10340 : Forces 13 101 8 [1,2,0,0,0,0,4,0,0,6,7,5] [] Required := by
  refine splitGap ?_ step22025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22026⟩, step22027⟩, step22028⟩, step22029⟩, True.intro⟩, step22030⟩, step22031⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4129 : Forces 13 101 7 [1,2,0,0,0,0,4,0,0,6,0,5] [] Required := by
  refine splitGap ?_ step10333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10334⟩, step10335⟩, step10336⟩, step10337⟩, True.intro⟩, step10338⟩, step10339⟩, True.intro⟩, step10340⟩, True.intro⟩
  decide +kernel

theorem step10341 : Forces 13 101 8 [1,2,0,0,0,0,4,0,0,0,6,5] [7] Required := by
  refine priced 18 [(1,p 0xcb2c92839344f2c518828c2),(1,p 0xcb299283913cd24418820c2),(1,p 0xca6990838f34b1c318818c2)] ?_
  decide +kernel

theorem step10342 : Forces 13 101 8 [1,2,7,0,0,0,4,0,0,0,6,5] [] Required := by
  refine priced 5 [(1,p 0x6574c941c89e58841842082102)] ?_
  decide +kernel

end Pure13L101
