import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step40845 : Forces 13 101 9 [1,4,0,7,0,0,6,0,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c9a239482c518828c2),(1,p 0xc98b5194c941c89e314824418820c2),(1,p 0xc98b5134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step40846 : Forces 13 101 9 [1,4,8,7,0,0,6,0,0,3,0,2] [] Required := by
  refine priced 10000 [(405,p 0x64c5a8caa520e4cf1ca40c51852882942),(121,p 0x64c5a8caa520e44f18a40a51852882942),(304,p 0xc98b51954941c89e3148),(40,p 0xc98b51954941c89a2948),(81,p 0xc98b5194c941c89a2948),(223,p 0xc98b5154c841c89a2948),(122,p 0xc98b5154c841c79a2948),(607,p 0xc98b5134c841c79a2948),(121,p 0xc98b5134c841c7962948)] ?_
  decide +kernel

theorem step84876 : Forces 13 101 10 [1,4,0,7,8,0,6,0,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c831439882c518828c2),(1,p 0x64c5a8ca64a0e447314318824418820c2),(1,p 0x3262d44d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step84877 : Forces 13 101 10 [1,4,9,7,8,0,6,0,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e4c83143988),(1,p 0x64c5a8ca64a0e4473143188),(1,p 0x3262d44d321071e318a)] ?_
  decide +kernel

theorem step84878 : Forces 13 101 10 [1,4,0,7,8,9,6,0,0,3,0,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step84879 : Forces 13 101 10 [1,4,0,7,8,0,6,9,0,3,0,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step84880 : Forces 13 101 10 [1,4,0,7,8,0,6,0,9,3,0,2] [] Required := by
  refine priced 10002 [(227,p 0x3262d431692a520e44731439882c518828c2),(1137,p 0x3262d431692a520e44731439882c418820c2),(454,p 0xc98b508420318c)] ?_
  decide +kernel

theorem step146046 : Forces 13 101 11 [1,4,0,7,8,0,6,0,0,3,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step146047 : Forces 13 101 11 [1,4,10,7,8,0,6,0,0,3,9,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step387135 : Forces 13 101 14 [1,4,0,7,8,10,6,0,0,3,9,2] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step387136 : Forces 13 101 14 [1,4,13,7,8,10,6,0,0,3,9,2] [] Required := by
  refine collision 1 4 4 7 24 ?_
  decide +kernel

theorem step450217 : Forces 13 101 18 [1,4,0,7,8,10,6,13,0,3,9,2] [17] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step450218 : Forces 13 101 18 [1,4,17,7,8,10,6,13,0,3,9,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step450219 : Forces 13 101 18 [1,4,0,7,8,10,6,13,17,3,9,2] [] Required := by
  refine collision 3 7 8 12 31 ?_
  decide +kernel

theorem step448115 : Forces 13 101 17 [1,4,0,7,8,10,6,13,0,3,9,2] [] Required := by
  refine splitGap ?_ step450217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450218⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450219⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step441017 : Forces 13 101 16 [1,4,0,7,8,10,6,13,0,3,9,2] [] Required := by
  refine advance 5 7 ?_ step448115
  decide +kernel

theorem step423860 : Forces 13 101 15 [1,4,0,7,8,10,6,13,0,3,9,2] [] Required := by
  refine advance 3 5 ?_ step441017
  decide +kernel

theorem step387137 : Forces 13 101 14 [1,4,0,7,8,10,6,13,0,3,9,2] [] Required := by
  refine advance 9 12 ?_ step423860
  decide +kernel

theorem step387138 : Forces 13 101 14 [1,4,0,7,8,10,6,0,13,3,9,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step318102 : Forces 13 101 13 [1,4,0,7,8,10,6,0,0,3,9,2] [] Required := by
  refine splitGap ?_ step387135 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step387136⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387137⟩, step387138⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224726 : Forces 13 101 12 [1,4,0,7,8,10,6,0,0,3,9,2] [] Required := by
  refine advance 9 11 ?_ step318102
  decide +kernel

theorem step146048 : Forces 13 101 11 [1,4,0,7,8,10,6,0,0,3,9,2] [] Required := by
  refine advance 10 12 ?_ step224726
  decide +kernel

theorem step387139 : Forces 13 101 14 [1,4,0,7,8,0,6,10,0,3,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step387140 : Forces 13 101 14 [1,4,13,7,8,0,6,10,0,3,9,2] [] Required := by
  refine priced 10 [(1,p 0x64c4a0524e4483143988),(2,p 0x318c)] ?_
  decide +kernel

theorem step450220 : Forces 13 101 18 [1,4,0,7,8,13,6,10,0,3,9,2] [17] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step450221 : Forces 13 101 18 [1,4,17,7,8,13,6,10,0,3,9,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step450222 : Forces 13 101 18 [1,4,0,7,8,13,6,10,17,3,9,2] [] Required := by
  refine collision 5 8 8 11 29 ?_
  decide +kernel

theorem step448116 : Forces 13 101 17 [1,4,0,7,8,13,6,10,0,3,9,2] [] Required := by
  refine splitGap ?_ step450220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450221⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450222⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step441018 : Forces 13 101 16 [1,4,0,7,8,13,6,10,0,3,9,2] [] Required := by
  refine advance 6 8 ?_ step448116
  decide +kernel

theorem step423861 : Forces 13 101 15 [1,4,0,7,8,13,6,10,0,3,9,2] [] Required := by
  refine advance 3 5 ?_ step441018
  decide +kernel

theorem step387141 : Forces 13 101 14 [1,4,0,7,8,13,6,10,0,3,9,2] [] Required := by
  refine advance 9 12 ?_ step423861
  decide +kernel

theorem step387142 : Forces 13 101 14 [1,4,0,7,8,0,6,10,13,3,9,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step318103 : Forces 13 101 13 [1,4,0,7,8,0,6,10,0,3,9,2] [] Required := by
  refine splitGap ?_ step387139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step387140⟩, True.intro⟩, True.intro⟩, step387141⟩, True.intro⟩, True.intro⟩, step387142⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224727 : Forces 13 101 12 [1,4,0,7,8,0,6,10,0,3,9,2] [] Required := by
  refine advance 9 11 ?_ step318103
  decide +kernel

theorem step146049 : Forces 13 101 11 [1,4,0,7,8,0,6,10,0,3,9,2] [] Required := by
  refine advance 10 12 ?_ step224727
  decide +kernel

theorem step146050 : Forces 13 101 11 [1,4,0,7,8,0,6,0,10,3,9,2] [] Required := by
  refine priced 10003 [(1429,p 0x2a4a0e3c731431882c418820c2),(2857,p 0x8420318c)] ?_
  decide +kernel

theorem step84881 : Forces 13 101 10 [1,4,0,7,8,0,6,0,0,3,9,2] [] Required := by
  refine splitGap ?_ step146046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146047⟩, True.intro⟩, True.intro⟩, step146048⟩, True.intro⟩, step146049⟩, step146050⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40847 : Forces 13 101 9 [1,4,0,7,8,0,6,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step84876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84877⟩, True.intro⟩, True.intro⟩, step84878⟩, True.intro⟩, step84879⟩, step84880⟩, True.intro⟩, step84881⟩, True.intro⟩
  decide +kernel

theorem step84882 : Forces 13 101 10 [1,4,0,7,0,8,6,0,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step84883 : Forces 13 101 10 [1,4,9,7,0,8,6,0,0,3,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step146051 : Forces 13 101 11 [1,4,0,7,9,8,6,0,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x19316a32c928389418420a2c518828c2),(1,p 0xc98b5194c941c420c24418820c2),(1,p 0x64c5a89a6420e1c318818c2)] ?_
  decide +kernel

theorem step146052 : Forces 13 101 11 [1,4,10,7,9,8,6,0,0,3,0,2] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step146053 : Forces 13 101 11 [1,4,0,7,9,8,6,10,0,3,0,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step146054 : Forces 13 101 11 [1,4,0,7,9,8,6,0,10,3,0,2] [] Required := by
  refine priced 10002 [(139,p 0x64c5a862d254a41c420c2c518828c2),(1111,p 0x64c5a862d254a41c420c2c418820c2),(139,p 0x64c5a862d254941c420c2c418820c2),(417,p 0x64c5a84210)] ?_
  decide +kernel

theorem step224728 : Forces 13 101 12 [1,4,0,7,9,8,6,0,0,3,10,2] [11] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step224729 : Forces 13 101 12 [1,4,11,7,9,8,6,0,0,3,10,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step224730 : Forces 13 101 12 [1,4,0,7,9,8,6,11,0,3,10,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step224731 : Forces 13 101 12 [1,4,0,7,9,8,6,0,11,3,10,2] [] Required := by
  refine collision 3 6 8 11 24 ?_
  decide +kernel

theorem step146055 : Forces 13 101 11 [1,4,0,7,9,8,6,0,0,3,10,2] [] Required := by
  refine splitGap ?_ step224728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224729⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224730⟩, step224731⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84884 : Forces 13 101 10 [1,4,0,7,9,8,6,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step146051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146052⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146053⟩, step146054⟩, True.intro⟩, step146055⟩, True.intro⟩
  decide +kernel

theorem step146056 : Forces 13 101 11 [1,4,0,7,0,8,6,9,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step146057 : Forces 13 101 11 [1,4,10,7,0,8,6,9,0,3,0,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step224732 : Forces 13 101 12 [1,4,0,7,10,8,6,9,0,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step224733 : Forces 13 101 12 [1,4,11,7,10,8,6,9,0,3,0,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step224734 : Forces 13 101 12 [1,4,0,7,10,8,6,9,11,3,0,2] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step224735 : Forces 13 101 12 [1,4,0,7,10,8,6,9,0,3,11,2] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step146058 : Forces 13 101 11 [1,4,0,7,10,8,6,9,0,3,0,2] [] Required := by
  refine splitGap ?_ step224732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224733⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224734⟩, True.intro⟩, step224735⟩, True.intro⟩
  decide +kernel

theorem step146059 : Forces 13 101 11 [1,4,0,7,0,8,6,9,10,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step146060 : Forces 13 101 11 [1,4,0,7,0,8,6,9,0,3,10,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step84885 : Forces 13 101 10 [1,4,0,7,0,8,6,9,0,3,0,2] [] Required := by
  refine splitGap ?_ step146056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146057⟩, True.intro⟩, step146058⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146059⟩, True.intro⟩, step146060⟩, True.intro⟩
  decide +kernel

theorem step84886 : Forces 13 101 10 [1,4,0,7,0,8,6,0,9,3,0,2] [] Required := by
  refine priced 10002 [(1250,p 0x3262d431692a520e21061e394824418820c2),(417,p 0x19316a18b49321071e394824418820c2)] ?_
  decide +kernel

theorem step84887 : Forces 13 101 10 [1,4,0,7,0,8,6,0,0,3,9,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step40848 : Forces 13 101 9 [1,4,0,7,0,8,6,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step84882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84883⟩, True.intro⟩, step84884⟩, True.intro⟩, True.intro⟩, step84885⟩, step84886⟩, True.intro⟩, step84887⟩, True.intro⟩
  decide +kernel

theorem step84888 : Forces 13 101 10 [1,4,0,7,0,0,6,8,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step84889 : Forces 13 101 10 [1,4,9,7,0,0,6,8,0,3,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step146061 : Forces 13 101 11 [1,4,0,7,9,0,6,8,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step146062 : Forces 13 101 11 [1,4,10,7,9,0,6,8,0,3,0,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step146063 : Forces 13 101 11 [1,4,0,7,9,10,6,8,0,3,0,2] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step146064 : Forces 13 101 11 [1,4,0,7,9,0,6,8,10,3,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831439882c518828c2),(1,p 0x64c5a862d2447314318824418820c2),(1,p 0x19316a1e318a1c318818c2)] ?_
  decide +kernel

theorem step224736 : Forces 13 101 12 [1,4,0,7,9,0,6,8,0,3,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step224737 : Forces 13 101 12 [1,4,11,7,9,0,6,8,0,3,10,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step450784 : Forces 13 101 19 [1,4,0,7,9,11,6,8,0,3,10,2] [18] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step450785 : Forces 13 101 19 [1,4,18,7,9,11,6,8,0,3,10,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step450786 : Forces 13 101 19 [1,4,0,7,9,11,6,8,18,3,10,2] [] Required := by
  refine collision 3 7 8 12 33 ?_
  decide +kernel

theorem step450223 : Forces 13 101 18 [1,4,0,7,9,11,6,8,0,3,10,2] [] Required := by
  refine splitGap ?_ step450784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450785⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450786⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step448117 : Forces 13 101 17 [1,4,0,7,9,11,6,8,0,3,10,2] [] Required := by
  refine advance 5 7 ?_ step450223
  decide +kernel

theorem step441019 : Forces 13 101 16 [1,4,0,7,9,11,6,8,0,3,10,2] [] Required := by
  refine advance 3 5 ?_ step448117
  decide +kernel

theorem step423862 : Forces 13 101 15 [1,4,0,7,9,11,6,8,0,3,10,2] [] Required := by
  refine advance 9 12 ?_ step441019
  decide +kernel

theorem step387143 : Forces 13 101 14 [1,4,0,7,9,11,6,8,0,3,10,2] [] Required := by
  refine advance 6 8 ?_ step423862
  decide +kernel

theorem step318104 : Forces 13 101 13 [1,4,0,7,9,11,6,8,0,3,10,2] [] Required := by
  refine advance 9 11 ?_ step387143
  decide +kernel

theorem step224738 : Forces 13 101 12 [1,4,0,7,9,11,6,8,0,3,10,2] [] Required := by
  refine advance 10 12 ?_ step318104
  decide +kernel

theorem step224739 : Forces 13 101 12 [1,4,0,7,9,0,6,8,11,3,10,2] [] Required := by
  refine collision 6 8 8 10 14 ?_
  decide +kernel

theorem step146065 : Forces 13 101 11 [1,4,0,7,9,0,6,8,0,3,10,2] [] Required := by
  refine splitGap ?_ step224736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224737⟩, True.intro⟩, True.intro⟩, step224738⟩, True.intro⟩, True.intro⟩, step224739⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step84890 : Forces 13 101 10 [1,4,0,7,9,0,6,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step146061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146062⟩, True.intro⟩, True.intro⟩, step146063⟩, True.intro⟩, True.intro⟩, step146064⟩, True.intro⟩, step146065⟩, True.intro⟩
  decide +kernel

theorem step146066 : Forces 13 101 11 [1,4,0,7,0,9,6,8,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step146067 : Forces 13 101 11 [1,4,10,7,0,9,6,8,0,3,0,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step224740 : Forces 13 101 12 [1,4,0,7,10,9,6,8,0,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step224741 : Forces 13 101 12 [1,4,11,7,10,9,6,8,0,3,0,2] [] Required := by
  refine collision 0 4 5 8 23 ?_
  decide +kernel

theorem step224742 : Forces 13 101 12 [1,4,0,7,10,9,6,8,11,3,0,2] [] Required := by
  refine collision 6 8 8 10 14 ?_
  decide +kernel

theorem step224743 : Forces 13 101 12 [1,4,0,7,10,9,6,8,0,3,11,2] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step146068 : Forces 13 101 11 [1,4,0,7,10,9,6,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step224740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224741⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224742⟩, True.intro⟩, step224743⟩, True.intro⟩
  decide +kernel

theorem step146069 : Forces 13 101 11 [1,4,0,7,0,9,6,8,10,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step146070 : Forces 13 101 11 [1,4,0,7,0,9,6,8,0,3,10,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step84891 : Forces 13 101 10 [1,4,0,7,0,9,6,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step146066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146067⟩, True.intro⟩, step146068⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146069⟩, True.intro⟩, step146070⟩, True.intro⟩
  decide +kernel

theorem step84892 : Forces 13 101 10 [1,4,0,7,0,0,6,8,9,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step84893 : Forces 13 101 10 [1,4,0,7,0,0,6,8,0,3,9,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step40849 : Forces 13 101 9 [1,4,0,7,0,0,6,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step84888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84889⟩, True.intro⟩, step84890⟩, step84891⟩, True.intro⟩, True.intro⟩, step84892⟩, True.intro⟩, step84893⟩, True.intro⟩
  decide +kernel

theorem step40850 : Forces 13 101 9 [1,4,0,7,0,0,6,0,8,3,0,2] [] Required := by
  refine priced 7 [(1,p 0x64c5a862d254a41c89e39482c418820c2)] ?_
  decide +kernel

theorem step84894 : Forces 13 101 10 [1,4,0,7,0,0,6,0,0,3,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step84895 : Forces 13 101 10 [1,4,9,7,0,0,6,0,0,3,8,2] [] Required := by
  refine collision 1 3 9 12 13 ?_
  decide +kernel

theorem step318105 : Forces 13 101 13 [1,4,0,7,9,0,6,0,0,3,8,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step318106 : Forces 13 101 13 [1,4,12,7,9,0,6,0,0,3,8,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step423863 : Forces 13 101 15 [1,4,0,7,9,12,6,0,0,3,8,2] [14] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step423864 : Forces 13 101 15 [1,4,14,7,9,12,6,0,0,3,8,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step441020 : Forces 13 101 16 [1,4,0,7,9,12,6,14,0,3,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step441021 : Forces 13 101 16 [1,4,15,7,9,12,6,14,0,3,8,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step441022 : Forces 13 101 16 [1,4,0,7,9,12,6,14,15,3,8,2] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step423865 : Forces 13 101 15 [1,4,0,7,9,12,6,14,0,3,8,2] [] Required := by
  refine splitGap ?_ step441020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441021⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441022⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423866 : Forces 13 101 15 [1,4,0,7,9,12,6,0,14,3,8,2] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step387144 : Forces 13 101 14 [1,4,0,7,9,12,6,0,0,3,8,2] [] Required := by
  refine splitGap ?_ step423863 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423864⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423865⟩, step423866⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318107 : Forces 13 101 13 [1,4,0,7,9,12,6,0,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step387144
  decide +kernel

theorem step423867 : Forces 13 101 15 [1,4,0,7,9,0,6,12,0,3,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step423868 : Forces 13 101 15 [1,4,14,7,9,0,6,12,0,3,8,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step441023 : Forces 13 101 16 [1,4,0,7,9,14,6,12,0,3,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step441024 : Forces 13 101 16 [1,4,15,7,9,14,6,12,0,3,8,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step441025 : Forces 13 101 16 [1,4,0,7,9,14,6,12,15,3,8,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step423869 : Forces 13 101 15 [1,4,0,7,9,14,6,12,0,3,8,2] [] Required := by
  refine splitGap ?_ step441023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441024⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441025⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step441026 : Forces 13 101 16 [1,4,0,7,9,0,6,12,14,3,8,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step441027 : Forces 13 101 16 [1,4,15,7,9,0,6,12,14,3,8,2] [] Required := by
  refine collision 0 4 8 12 27 ?_
  decide +kernel

theorem step441028 : Forces 13 101 16 [1,4,0,7,9,15,6,12,14,3,8,2] [] Required := by
  refine collision 3 7 7 11 37 ?_
  decide +kernel

theorem step423870 : Forces 13 101 15 [1,4,0,7,9,0,6,12,14,3,8,2] [] Required := by
  refine splitGap ?_ step441026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441027⟩, True.intro⟩, True.intro⟩, step441028⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387145 : Forces 13 101 14 [1,4,0,7,9,0,6,12,0,3,8,2] [] Required := by
  refine splitGap ?_ step423867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423868⟩, True.intro⟩, True.intro⟩, step423869⟩, True.intro⟩, True.intro⟩, step423870⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318108 : Forces 13 101 13 [1,4,0,7,9,0,6,12,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step387145
  decide +kernel

theorem step318109 : Forces 13 101 13 [1,4,0,7,9,0,6,0,12,3,8,2] [] Required := by
  refine priced 1 [(1,p 0x10840631818c6)] ?_
  decide +kernel

theorem step224744 : Forces 13 101 12 [1,4,0,7,9,0,6,0,0,3,8,2] [] Required := by
  refine splitGap ?_ step318105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step318106⟩, True.intro⟩, True.intro⟩, step318107⟩, True.intro⟩, step318108⟩, step318109⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146071 : Forces 13 101 11 [1,4,0,7,9,0,6,0,0,3,8,2] [] Required := by
  refine advance 9 11 ?_ step224744
  decide +kernel

theorem step84896 : Forces 13 101 10 [1,4,0,7,9,0,6,0,0,3,8,2] [] Required := by
  refine advance 10 12 ?_ step146071
  decide +kernel

theorem step318110 : Forces 13 101 13 [1,4,0,7,0,9,6,0,0,3,8,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step318111 : Forces 13 101 13 [1,4,12,7,0,9,6,0,0,3,8,2] [] Required := by
  refine priced 10001 [(1667,p 0x55121071a3148),(3333,p 0x548420294a)] ?_
  decide +kernel

theorem step423871 : Forces 13 101 15 [1,4,0,7,12,9,6,0,0,3,8,2] [14] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step423872 : Forces 13 101 15 [1,4,14,7,12,9,6,0,0,3,8,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step448118 : Forces 13 101 17 [1,4,0,7,12,9,6,14,0,3,8,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step448119 : Forces 13 101 17 [1,4,16,7,12,9,6,14,0,3,8,2] [] Required := by
  refine collision 1 3 6 8 20 ?_
  decide +kernel

theorem step448120 : Forces 13 101 17 [1,4,0,7,12,9,6,14,16,3,8,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step441029 : Forces 13 101 16 [1,4,0,7,12,9,6,14,0,3,8,2] [] Required := by
  refine splitGap ?_ step448118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448119⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448120⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423873 : Forces 13 101 15 [1,4,0,7,12,9,6,14,0,3,8,2] [] Required := by
  refine advance 5 7 ?_ step441029
  decide +kernel

theorem step423874 : Forces 13 101 15 [1,4,0,7,12,9,6,0,14,3,8,2] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step387146 : Forces 13 101 14 [1,4,0,7,12,9,6,0,0,3,8,2] [] Required := by
  refine splitGap ?_ step423871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423872⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423873⟩, step423874⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318112 : Forces 13 101 13 [1,4,0,7,12,9,6,0,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step387146
  decide +kernel

theorem step423875 : Forces 13 101 15 [1,4,0,7,0,9,6,12,0,3,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step423876 : Forces 13 101 15 [1,4,14,7,0,9,6,12,0,3,8,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step448121 : Forces 13 101 17 [1,4,0,7,14,9,6,12,0,3,8,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step448122 : Forces 13 101 17 [1,4,16,7,14,9,6,12,0,3,8,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step448123 : Forces 13 101 17 [1,4,0,7,14,9,6,12,16,3,8,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step441030 : Forces 13 101 16 [1,4,0,7,14,9,6,12,0,3,8,2] [] Required := by
  refine splitGap ?_ step448121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448122⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448123⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423877 : Forces 13 101 15 [1,4,0,7,14,9,6,12,0,3,8,2] [] Required := by
  refine advance 5 7 ?_ step441030
  decide +kernel

theorem step423878 : Forces 13 101 15 [1,4,0,7,0,9,6,12,14,3,8,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step387147 : Forces 13 101 14 [1,4,0,7,0,9,6,12,0,3,8,2] [] Required := by
  refine splitGap ?_ step423875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423876⟩, True.intro⟩, step423877⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423878⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318113 : Forces 13 101 13 [1,4,0,7,0,9,6,12,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step387147
  decide +kernel

theorem step318114 : Forces 13 101 13 [1,4,0,7,0,9,6,0,12,3,8,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step224745 : Forces 13 101 12 [1,4,0,7,0,9,6,0,0,3,8,2] [] Required := by
  refine splitGap ?_ step318110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step318111⟩, True.intro⟩, step318112⟩, True.intro⟩, True.intro⟩, step318113⟩, step318114⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146072 : Forces 13 101 11 [1,4,0,7,0,9,6,0,0,3,8,2] [] Required := by
  refine advance 9 11 ?_ step224745
  decide +kernel

theorem step84897 : Forces 13 101 10 [1,4,0,7,0,9,6,0,0,3,8,2] [] Required := by
  refine advance 10 12 ?_ step146072
  decide +kernel

theorem step318115 : Forces 13 101 13 [1,4,0,7,0,0,6,9,0,3,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step318116 : Forces 13 101 13 [1,4,12,7,0,0,6,9,0,3,8,2] [] Required := by
  refine priced 2 [(1,p 0xa4a47962948)] ?_
  decide +kernel

theorem step423879 : Forces 13 101 15 [1,4,0,7,12,0,6,9,0,3,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step423880 : Forces 13 101 15 [1,4,14,7,12,0,6,9,0,3,8,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step448124 : Forces 13 101 17 [1,4,0,7,12,14,6,9,0,3,8,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step448125 : Forces 13 101 17 [1,4,16,7,12,14,6,9,0,3,8,2] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step448126 : Forces 13 101 17 [1,4,0,7,12,14,6,9,16,3,8,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step441031 : Forces 13 101 16 [1,4,0,7,12,14,6,9,0,3,8,2] [] Required := by
  refine splitGap ?_ step448124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448125⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448126⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423881 : Forces 13 101 15 [1,4,0,7,12,14,6,9,0,3,8,2] [] Required := by
  refine advance 6 8 ?_ step441031
  decide +kernel

theorem step423882 : Forces 13 101 15 [1,4,0,7,12,0,6,9,14,3,8,2] [] Required := by
  refine priced 10 [(1,p 0x44831439882c518828c2),(1,p 0x731818c6)] ?_
  decide +kernel

theorem step387148 : Forces 13 101 14 [1,4,0,7,12,0,6,9,0,3,8,2] [] Required := by
  refine splitGap ?_ step423879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423880⟩, True.intro⟩, True.intro⟩, step423881⟩, True.intro⟩, True.intro⟩, step423882⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318117 : Forces 13 101 13 [1,4,0,7,12,0,6,9,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step387148
  decide +kernel

theorem step423883 : Forces 13 101 15 [1,4,0,7,0,12,6,9,0,3,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step423884 : Forces 13 101 15 [1,4,14,7,0,12,6,9,0,3,8,2] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step448127 : Forces 13 101 17 [1,4,0,7,14,12,6,9,0,3,8,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step448128 : Forces 13 101 17 [1,4,16,7,14,12,6,9,0,3,8,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step448129 : Forces 13 101 17 [1,4,0,7,14,12,6,9,16,3,8,2] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step441032 : Forces 13 101 16 [1,4,0,7,14,12,6,9,0,3,8,2] [] Required := by
  refine splitGap ?_ step448127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448128⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448129⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423885 : Forces 13 101 15 [1,4,0,7,14,12,6,9,0,3,8,2] [] Required := by
  refine advance 6 8 ?_ step441032
  decide +kernel

theorem step423886 : Forces 13 101 15 [1,4,0,7,0,12,6,9,14,3,8,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step387149 : Forces 13 101 14 [1,4,0,7,0,12,6,9,0,3,8,2] [] Required := by
  refine splitGap ?_ step423883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423884⟩, True.intro⟩, step423885⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423886⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318118 : Forces 13 101 13 [1,4,0,7,0,12,6,9,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step387149
  decide +kernel

theorem step318119 : Forces 13 101 13 [1,4,0,7,0,0,6,9,12,3,8,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step224746 : Forces 13 101 12 [1,4,0,7,0,0,6,9,0,3,8,2] [] Required := by
  refine splitGap ?_ step318115 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step318116⟩, True.intro⟩, step318117⟩, step318118⟩, True.intro⟩, True.intro⟩, step318119⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146073 : Forces 13 101 11 [1,4,0,7,0,0,6,9,0,3,8,2] [] Required := by
  refine advance 9 11 ?_ step224746
  decide +kernel

theorem step84898 : Forces 13 101 10 [1,4,0,7,0,0,6,9,0,3,8,2] [] Required := by
  refine advance 10 12 ?_ step146073
  decide +kernel

theorem step84899 : Forces 13 101 10 [1,4,0,7,0,0,6,0,9,3,8,2] [] Required := by
  refine priced 25 [(1,p 0x64a41c99e39482c418820c2),(3,p 0x54941c79e314824418820c2),(2,p 0x1a294a),(1,p 0x294a)] ?_
  decide +kernel

theorem step40851 : Forces 13 101 9 [1,4,0,7,0,0,6,0,0,3,8,2] [] Required := by
  refine splitGap ?_ step84894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step84895⟩, True.intro⟩, step84896⟩, step84897⟩, True.intro⟩, step84898⟩, step84899⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18396 : Forces 13 101 8 [1,4,0,7,0,0,6,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step40845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40846⟩, True.intro⟩, step40847⟩, step40848⟩, True.intro⟩, step40849⟩, step40850⟩, True.intro⟩, step40851⟩, True.intro⟩
  decide +kernel

end Pure13L101
