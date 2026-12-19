import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7315 : Forces 14 118 9 [1,3,0,0,0,0,5,6,0,0,0,7,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6db2d2814939344f34518828c2),(2,p 0x1b6d529281293913cd24418820c2),(2,p 0xdaa992940f3491c318818c2)] ?_
  decide +kernel

theorem step7316 : Forces 14 118 9 [1,3,8,0,0,0,5,6,0,0,0,7,2] [] Required := by
  refine collision 1 3 6 8 11 ?_
  decide +kernel

theorem step28523 : Forces 14 118 11 [1,3,0,8,0,0,5,6,0,0,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c9a2394834518828c2),(2,p 0xdb6a94940949c89e314824418820c2),(2,p 0x1b55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step28524 : Forces 14 118 11 [1,3,10,8,0,0,5,6,0,0,0,7,2] [] Required := by
  refine priced 10000 [(110,p 0x6db54a4a0524e4d118a40a51852882942),(663,p 0x6db54a4a04a4e44f18a40a51852882942),(56,p 0xdb6a94940949c89e3148),(552,p 0xdb6a94940949c89a2948),(111,p 0xdaea94940949c89a2948),(276,p 0xdaaa92940949c89a2948),(166,p 0xbaaa92940949c8962948),(276,p 0x1755325281e294a)] ?_
  decide +kernel

theorem step28525 : Forces 14 118 11 [1,3,0,8,10,0,5,6,0,0,0,7,2] [] Required := by
  refine priced 9999 [(370,p 0x6db6cb4a0524e4c831441882c518828c2),(556,p 0x6db5ca4a0524e4c831439882c518828c2),(185,p 0x6db5ca4a0524e44731439882c518828c2),(185,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step28526 : Forces 14 118 11 [1,3,0,8,0,10,5,6,0,0,0,7,2] [] Required := by
  refine priced 6 [(1,p 0x6db54a4a04a4e25261e394824418820c2)] ?_
  decide +kernel

theorem step91939 : Forces 14 118 13 [1,3,0,8,0,0,5,6,10,0,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step91940 : Forces 14 118 13 [1,3,12,8,0,0,5,6,10,0,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step91941 : Forces 14 118 13 [1,3,0,8,12,0,5,6,10,0,0,7,2] [] Required := by
  refine priced 10000 [(278,p 0x36d9aa48b5205a8e4c831439882c518828c2),(833,p 0x36d96a48a520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step91942 : Forces 14 118 13 [1,3,0,8,0,12,5,6,10,0,0,7,2] [] Required := by
  refine priced 10002 [(1111,p 0x1b6cb5245290294722394824418820c2),(556,p 0x6d529491e294824418820c2)] ?_
  decide +kernel

theorem step91943 : Forces 14 118 13 [1,3,0,8,0,0,5,6,10,12,0,7,2] [] Required := by
  refine priced 9999 [(444,p 0x366ad435691ab40b59caa641482c518828c2),(223,p 0xd9ab50b5a49a239482c518828c2),(666,p 0x6cb5a889a294824418820c2)] ?_
  decide +kernel

theorem step91944 : Forces 14 118 13 [1,3,0,8,0,0,5,6,10,0,12,7,2] [] Required := by
  refine collision 6 9 10 13 21 ?_
  decide +kernel

theorem step52673 : Forces 14 118 12 [1,3,0,8,0,0,5,6,10,0,0,7,2] [] Required := by
  refine splitGap ?_ step91939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91940⟩, True.intro⟩, step91941⟩, step91942⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91943⟩, step91944⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28527 : Forces 14 118 11 [1,3,0,8,0,0,5,6,10,0,0,7,2] [] Required := by
  refine advance 6 8 ?_ step52673
  decide +kernel

theorem step91945 : Forces 14 118 13 [1,3,0,8,0,0,5,6,0,10,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a2394834518828c2),(2,p 0x6cd5a8a94940949c89e314824418820c2),(2,p 0x1ab59325281e314a1c318818c2)] ?_
  decide +kernel

theorem step91946 : Forces 14 118 13 [1,3,12,8,0,0,5,6,0,10,0,7,2] [] Required := by
  refine priced 10000 [(588,p 0x366ad45ca4a0524e4d11ca40a51852882942),(588,p 0x6cd5a8a94940949c89e3148),(589,p 0x6cb5a8a92940949c7962948)] ?_
  decide +kernel

theorem step91947 : Forces 14 118 13 [1,3,0,8,12,0,5,6,0,10,0,7,2] [] Required := by
  refine priced 10001 [(556,p 0x366ad46cb4a0524e4c831441882c518828c2),(555,p 0x366ad45ca4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step91948 : Forces 14 118 13 [1,3,0,8,0,12,5,6,0,10,0,7,2] [] Required := by
  refine priced 10002 [(196,p 0x366ad45ca4a0524e25262239482c518828c2),(392,p 0x366ad45ca4a0524e252622394824418820c2),(196,p 0x366ad454a4a0524e252622394824418820c2),(785,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step91949 : Forces 14 118 13 [1,3,0,8,0,0,5,6,12,10,0,7,2] [] Required := by
  refine priced 9999 [(444,p 0x366ad435691ab40b59caa641482c518828c2),(223,p 0xd9ab50b5a49a239482c518828c2),(666,p 0x6cb5a889a294824418820c2)] ?_
  decide +kernel

theorem step135512 : Forces 14 118 14 [1,3,0,8,0,0,5,6,0,10,12,7,2] [13] Required := by
  refine priced 58 [(4,p 0xd96940a49c9a2394834518828c2),(2,p 0xa94940949c89e314824418820c2),(2,p 0x1325281e314a1c318818c2)] ?_
  decide +kernel

theorem step135513 : Forces 14 118 14 [1,3,13,8,0,0,5,6,0,10,12,7,2] [] Required := by
  refine collision 2 4 10 13 21 ?_
  decide +kernel

theorem step135514 : Forces 14 118 14 [1,3,0,8,13,0,5,6,0,10,12,7,2] [] Required := by
  refine collision 3 5 10 13 21 ?_
  decide +kernel

theorem step135515 : Forces 14 118 14 [1,3,0,8,0,13,5,6,0,10,12,7,2] [] Required := by
  refine priced 10003 [(556,p 0x5ca4a0524e252622394824418820c2),(1111,p 0x2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step135516 : Forces 14 118 14 [1,3,0,8,0,0,5,6,13,10,12,7,2] [] Required := by
  refine collision 7 9 10 12 19 ?_
  decide +kernel

theorem step91950 : Forces 14 118 13 [1,3,0,8,0,0,5,6,0,10,12,7,2] [] Required := by
  refine splitGap ?_ step135512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135513⟩, True.intro⟩, step135514⟩, step135515⟩, True.intro⟩, True.intro⟩, step135516⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52674 : Forces 14 118 12 [1,3,0,8,0,0,5,6,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step91945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91946⟩, True.intro⟩, step91947⟩, step91948⟩, True.intro⟩, True.intro⟩, step91949⟩, True.intro⟩, step91950⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28528 : Forces 14 118 11 [1,3,0,8,0,0,5,6,0,10,0,7,2] [] Required := by
  refine advance 6 8 ?_ step52674
  decide +kernel

theorem step91951 : Forces 14 118 13 [1,3,0,8,0,0,5,6,0,0,10,7,2] [12] Required := by
  refine priced 58 [(4,p 0x36d96940a49c9a2394834518828c2),(2,p 0x36a94940949c89e314824418820c2),(2,p 0x55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step91952 : Forces 14 118 13 [1,3,12,8,0,0,5,6,0,0,10,7,2] [] Required := by
  refine priced 11 [(1,p 0x1b54a4a04a4e44f14a40a51852882942),(2,p 0x2e992940949c7962948)] ?_
  decide +kernel

theorem step135517 : Forces 14 118 14 [1,3,0,8,12,0,5,6,0,0,10,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step135518 : Forces 14 118 14 [1,3,13,8,12,0,5,6,0,0,10,7,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step135519 : Forces 14 118 14 [1,3,0,8,12,13,5,6,0,0,10,7,2] [] Required := by
  refine priced 9 [(1,p 0x36b96940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step135520 : Forces 14 118 14 [1,3,0,8,12,0,5,6,13,0,10,7,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step162122 : Forces 14 118 15 [1,3,0,8,12,0,5,6,0,13,10,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step162123 : Forces 14 118 15 [1,3,14,8,12,0,5,6,0,13,10,7,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step162124 : Forces 14 118 15 [1,3,0,8,12,14,5,6,0,13,10,7,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step162125 : Forces 14 118 15 [1,3,0,8,12,0,5,6,14,13,10,7,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step135521 : Forces 14 118 14 [1,3,0,8,12,0,5,6,0,13,10,7,2] [] Required := by
  refine splitGap ?_ step162122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162123⟩, True.intro⟩, True.intro⟩, step162124⟩, True.intro⟩, True.intro⟩, step162125⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91953 : Forces 14 118 13 [1,3,0,8,12,0,5,6,0,0,10,7,2] [] Required := by
  refine splitGap ?_ step135517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135518⟩, True.intro⟩, True.intro⟩, step135519⟩, True.intro⟩, True.intro⟩, step135520⟩, step135521⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91954 : Forces 14 118 13 [1,3,0,8,0,12,5,6,0,0,10,7,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step135522 : Forces 14 118 14 [1,3,0,8,0,0,5,6,12,0,10,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step135523 : Forces 14 118 14 [1,3,13,8,0,0,5,6,12,0,10,7,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step162126 : Forces 14 118 15 [1,3,0,8,13,0,5,6,12,0,10,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step162127 : Forces 14 118 15 [1,3,14,8,13,0,5,6,12,0,10,7,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step162128 : Forces 14 118 15 [1,3,0,8,13,14,5,6,12,0,10,7,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step162129 : Forces 14 118 15 [1,3,0,8,13,0,5,6,12,14,10,7,2] [] Required := by
  refine priced 16 [(1,p 0x4c831441882c518828c2),(1,p 0x44731431882c418820c2)] ?_
  decide +kernel

theorem step135524 : Forces 14 118 14 [1,3,0,8,13,0,5,6,12,0,10,7,2] [] Required := by
  refine splitGap ?_ step162126 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162127⟩, True.intro⟩, True.intro⟩, step162128⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162129⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135525 : Forces 14 118 14 [1,3,0,8,0,13,5,6,12,0,10,7,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step135526 : Forces 14 118 14 [1,3,0,8,0,0,5,6,12,13,10,7,2] [] Required := by
  refine collision 6 9 9 11 23 ?_
  decide +kernel

theorem step91955 : Forces 14 118 13 [1,3,0,8,0,0,5,6,12,0,10,7,2] [] Required := by
  refine splitGap ?_ step135522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135523⟩, True.intro⟩, step135524⟩, step135525⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135526⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135527 : Forces 14 118 14 [1,3,0,8,0,0,5,6,0,12,10,7,2] [13] Required := by
  refine priced 58 [(4,p 0xd96940a49c9a2394834518828c2),(2,p 0xa94940949c89e314824418820c2),(2,p 0x1325281e314a1c318818c2)] ?_
  decide +kernel

theorem step135528 : Forces 14 118 14 [1,3,13,8,0,0,5,6,0,12,10,7,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step162130 : Forces 14 118 15 [1,3,0,8,13,0,5,6,0,12,10,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step162131 : Forces 14 118 15 [1,3,14,8,13,0,5,6,0,12,10,7,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step162132 : Forces 14 118 15 [1,3,0,8,13,14,5,6,0,12,10,7,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step162133 : Forces 14 118 15 [1,3,0,8,13,0,5,6,14,12,10,7,2] [] Required := by
  refine priced 16 [(1,p 0x4c831441882c518828c2),(1,p 0x44731431882c418820c2)] ?_
  decide +kernel

theorem step135529 : Forces 14 118 14 [1,3,0,8,13,0,5,6,0,12,10,7,2] [] Required := by
  refine splitGap ?_ step162130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162131⟩, True.intro⟩, True.intro⟩, step162132⟩, True.intro⟩, True.intro⟩, step162133⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162134 : Forces 14 118 15 [1,3,0,8,0,13,5,6,0,12,10,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e252622394834518828c2),(2,p 0x2a525025271e314824418820c2),(2,p 0x4c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step162135 : Forces 14 118 15 [1,3,14,8,0,13,5,6,0,12,10,7,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step162136 : Forces 14 118 15 [1,3,0,8,14,13,5,6,0,12,10,7,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step162137 : Forces 14 118 15 [1,3,0,8,0,13,5,6,14,12,10,7,2] [] Required := by
  refine priced 6 [(1,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step135530 : Forces 14 118 14 [1,3,0,8,0,13,5,6,0,12,10,7,2] [] Required := by
  refine splitGap ?_ step162134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162135⟩, True.intro⟩, step162136⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162137⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135531 : Forces 14 118 14 [1,3,0,8,0,0,5,6,13,12,10,7,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step91956 : Forces 14 118 13 [1,3,0,8,0,0,5,6,0,12,10,7,2] [] Required := by
  refine splitGap ?_ step135527 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135528⟩, True.intro⟩, step135529⟩, step135530⟩, True.intro⟩, True.intro⟩, step135531⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52675 : Forces 14 118 12 [1,3,0,8,0,0,5,6,0,0,10,7,2] [] Required := by
  refine splitGap ?_ step91951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91952⟩, True.intro⟩, step91953⟩, step91954⟩, True.intro⟩, True.intro⟩, step91955⟩, step91956⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28529 : Forces 14 118 11 [1,3,0,8,0,0,5,6,0,0,10,7,2] [] Required := by
  refine advance 6 8 ?_ step52675
  decide +kernel

theorem step15152 : Forces 14 118 10 [1,3,0,8,0,0,5,6,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step28523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28524⟩, True.intro⟩, step28525⟩, step28526⟩, True.intro⟩, True.intro⟩, step28527⟩, step28528⟩, step28529⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7317 : Forces 14 118 9 [1,3,0,8,0,0,5,6,0,0,0,7,2] [] Required := by
  refine advance 11 13 ?_ step15152
  decide +kernel

theorem step28530 : Forces 14 118 11 [1,3,0,0,8,0,5,6,0,0,0,7,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f34518828c2),(2,p 0xdb6a94940949c88e628d24418820c2),(2,p 0x6d54c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step28531 : Forces 14 118 11 [1,3,10,0,8,0,5,6,0,0,0,7,2] [] Required := by
  refine priced 10 [(1,p 0x6db5ca4a04a4e44831468a41852082902),(1,p 0xbaa99294063182108),(2,p 0x175494a4318c)] ?_
  decide +kernel

theorem step28532 : Forces 14 118 11 [1,3,0,10,8,0,5,6,0,0,0,7,2] [] Required := by
  refine priced 9999 [(370,p 0x6db6cb4a0524e4c831441882c518828c2),(556,p 0x6db5ca4a0524e4c831439882c518828c2),(185,p 0x6db5ca4a0524e44731439882c518828c2),(185,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step28533 : Forces 14 118 11 [1,3,0,0,8,10,5,6,0,0,0,7,2] [] Required := by
  refine priced 6 [(1,p 0x36daa5250252712930d24418820c2)] ?_
  decide +kernel

theorem step91957 : Forces 14 118 13 [1,3,0,0,8,0,5,6,10,0,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step91958 : Forces 14 118 13 [1,3,12,0,8,0,5,6,10,0,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step91959 : Forces 14 118 13 [1,3,0,12,8,0,5,6,10,0,0,7,2] [] Required := by
  refine priced 10000 [(278,p 0x36d9aa48b5205a8e4c831439882c518828c2),(833,p 0x36d96a48a520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step91960 : Forces 14 118 13 [1,3,0,0,8,12,5,6,10,0,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xdb65a92294814a38f2c418820c2),(1,p 0x36a94a48b1c318818c2)] ?_
  decide +kernel

theorem step91961 : Forces 14 118 13 [1,3,0,0,8,0,5,6,10,12,0,7,2] [] Required := by
  refine priced 10 [(1,p 0x1b356a1ab48b5a0992628f2c518828c2)] ?_
  decide +kernel

theorem step91962 : Forces 14 118 13 [1,3,0,0,8,0,5,6,10,0,12,7,2] [] Required := by
  refine collision 6 9 10 13 21 ?_
  decide +kernel

theorem step52676 : Forces 14 118 12 [1,3,0,0,8,0,5,6,10,0,0,7,2] [] Required := by
  refine splitGap ?_ step91957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91958⟩, step91959⟩, True.intro⟩, step91960⟩, True.intro⟩, True.intro⟩, True.intro⟩, step91961⟩, step91962⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28534 : Forces 14 118 11 [1,3,0,0,8,0,5,6,10,0,0,7,2] [] Required := by
  refine advance 6 8 ?_ step52676
  decide +kernel

theorem step91963 : Forces 14 118 13 [1,3,0,0,8,0,5,6,0,10,0,7,2] [12] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step91964 : Forces 14 118 13 [1,3,12,0,8,0,5,6,0,10,0,7,2] [] Required := by
  refine priced 10000 [(526,p 0x366ad45ca4a0524e44831468a41852082902),(1053,p 0x366ad454a4a0524e44831458841842082102)] ?_
  decide +kernel

theorem step91965 : Forces 14 118 13 [1,3,0,12,8,0,5,6,0,10,0,7,2] [] Required := by
  refine priced 9999 [(444,p 0x366ad46cb4a0524e4c831441882c518828c2),(445,p 0x366ad45ca4a0524e4c831439882c518828c2),(222,p 0x366ad45ca4a0524e44831431882c518828c2)] ?_
  decide +kernel

theorem step91966 : Forces 14 118 13 [1,3,0,0,8,12,5,6,0,10,0,7,2] [] Required := by
  refine priced 9999 [(81,p 0x366ad46cc4a05a4e29261292912c518828c2),(407,p 0x1b356a2e5250292712930f2c518828c2),(650,p 0xd9ab515292812938d24418820c2),(569,p 0xd96b515252812938b1c318818c2)] ?_
  decide +kernel

theorem step91967 : Forces 14 118 13 [1,3,0,0,8,0,5,6,12,10,0,7,2] [] Required := by
  refine priced 10003 [(526,p 0x366ad4356916b40b59ca92628f2c518828c2),(132,p 0x366ad4356916b40b59c990628d2c518828c2),(395,p 0xd9ab50b5a4990628d2c518828c2)] ?_
  decide +kernel

theorem step135532 : Forces 14 118 14 [1,3,0,0,8,0,5,6,0,10,12,7,2] [13] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step135533 : Forces 14 118 14 [1,3,13,0,8,0,5,6,0,10,12,7,2] [] Required := by
  refine priced 10002 [(323,p 0x5ca4a0524e44831468a41852082902),(645,p 0x5ca4a0524e44831458a41842082102),(645,p 0x54a4a04a4e44831458841842082102)] ?_
  decide +kernel

theorem step135534 : Forces 14 118 14 [1,3,0,13,8,0,5,6,0,10,12,7,2] [] Required := by
  refine collision 3 5 10 13 21 ?_
  decide +kernel

theorem step135535 : Forces 14 118 14 [1,3,0,0,8,13,5,6,0,10,12,7,2] [] Required := by
  refine collision 4 6 10 13 21 ?_
  decide +kernel

theorem step135536 : Forces 14 118 14 [1,3,0,0,8,0,5,6,13,10,12,7,2] [] Required := by
  refine collision 7 9 10 12 19 ?_
  decide +kernel

theorem step91968 : Forces 14 118 13 [1,3,0,0,8,0,5,6,0,10,12,7,2] [] Required := by
  refine splitGap ?_ step135532 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135533⟩, step135534⟩, True.intro⟩, step135535⟩, True.intro⟩, True.intro⟩, step135536⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52677 : Forces 14 118 12 [1,3,0,0,8,0,5,6,0,10,0,7,2] [] Required := by
  refine splitGap ?_ step91963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91964⟩, step91965⟩, True.intro⟩, step91966⟩, True.intro⟩, True.intro⟩, step91967⟩, True.intro⟩, step91968⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28535 : Forces 14 118 11 [1,3,0,0,8,0,5,6,0,10,0,7,2] [] Required := by
  refine advance 6 8 ?_ step52677
  decide +kernel

theorem step91969 : Forces 14 118 13 [1,3,0,0,8,0,5,6,0,0,10,7,2] [12] Required := by
  refine priced 58 [(4,p 0x36d96940a49c990628f34518828c2),(2,p 0x36a94940949c88e628d24418820c2),(2,p 0x154c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step91970 : Forces 14 118 13 [1,3,12,0,8,0,5,6,0,0,10,7,2] [] Required := by
  refine priced 1 [(1,p 0xa9294863182108)] ?_
  decide +kernel

theorem step135537 : Forces 14 118 14 [1,3,0,12,8,0,5,6,0,0,10,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step135538 : Forces 14 118 14 [1,3,13,12,8,0,5,6,0,0,10,7,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step135539 : Forces 14 118 14 [1,3,0,12,8,13,5,6,0,0,10,7,2] [] Required := by
  refine priced 9 [(1,p 0x36b96940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step135540 : Forces 14 118 14 [1,3,0,12,8,0,5,6,13,0,10,7,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step162138 : Forces 14 118 15 [1,3,0,12,8,0,5,6,0,13,10,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step162139 : Forces 14 118 15 [1,3,14,12,8,0,5,6,0,13,10,7,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step162140 : Forces 14 118 15 [1,3,0,12,8,14,5,6,0,13,10,7,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step162141 : Forces 14 118 15 [1,3,0,12,8,0,5,6,14,13,10,7,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step135541 : Forces 14 118 14 [1,3,0,12,8,0,5,6,0,13,10,7,2] [] Required := by
  refine splitGap ?_ step162138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162139⟩, True.intro⟩, True.intro⟩, step162140⟩, True.intro⟩, True.intro⟩, step162141⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91971 : Forces 14 118 13 [1,3,0,12,8,0,5,6,0,0,10,7,2] [] Required := by
  refine splitGap ?_ step135537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135538⟩, True.intro⟩, True.intro⟩, step135539⟩, True.intro⟩, True.intro⟩, step135540⟩, step135541⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91972 : Forces 14 118 13 [1,3,0,0,8,12,5,6,0,0,10,7,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step135542 : Forces 14 118 14 [1,3,0,0,8,0,5,6,12,0,10,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step135543 : Forces 14 118 14 [1,3,13,0,8,0,5,6,12,0,10,7,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step162142 : Forces 14 118 15 [1,3,0,13,8,0,5,6,12,0,10,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step162143 : Forces 14 118 15 [1,3,14,13,8,0,5,6,12,0,10,7,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step162144 : Forces 14 118 15 [1,3,0,13,8,14,5,6,12,0,10,7,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step162145 : Forces 14 118 15 [1,3,0,13,8,0,5,6,12,14,10,7,2] [] Required := by
  refine priced 9999 [(1111,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step135544 : Forces 14 118 14 [1,3,0,13,8,0,5,6,12,0,10,7,2] [] Required := by
  refine splitGap ?_ step162142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162143⟩, True.intro⟩, True.intro⟩, step162144⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162145⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135545 : Forces 14 118 14 [1,3,0,0,8,13,5,6,12,0,10,7,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step135546 : Forces 14 118 14 [1,3,0,0,8,0,5,6,12,13,10,7,2] [] Required := by
  refine collision 6 9 9 11 23 ?_
  decide +kernel

theorem step91973 : Forces 14 118 13 [1,3,0,0,8,0,5,6,12,0,10,7,2] [] Required := by
  refine splitGap ?_ step135542 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135543⟩, step135544⟩, True.intro⟩, step135545⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135546⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135547 : Forces 14 118 14 [1,3,0,0,8,0,5,6,0,12,10,7,2] [13] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step135548 : Forces 14 118 14 [1,3,13,0,8,0,5,6,0,12,10,7,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step162146 : Forces 14 118 15 [1,3,0,13,8,0,5,6,0,12,10,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step162147 : Forces 14 118 15 [1,3,14,13,8,0,5,6,0,12,10,7,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step162148 : Forces 14 118 15 [1,3,0,13,8,14,5,6,0,12,10,7,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step162149 : Forces 14 118 15 [1,3,0,13,8,0,5,6,14,12,10,7,2] [] Required := by
  refine priced 9999 [(1111,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step135549 : Forces 14 118 14 [1,3,0,13,8,0,5,6,0,12,10,7,2] [] Required := by
  refine splitGap ?_ step162146 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162147⟩, True.intro⟩, True.intro⟩, step162148⟩, True.intro⟩, True.intro⟩, step162149⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135550 : Forces 14 118 14 [1,3,0,0,8,13,5,6,0,12,10,7,2] [] Required := by
  refine priced 9 [(1,p 0x15292812938d24418820c2),(1,p 0x15252812938b1c318818c2)] ?_
  decide +kernel

theorem step135551 : Forces 14 118 14 [1,3,0,0,8,0,5,6,13,12,10,7,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step91974 : Forces 14 118 13 [1,3,0,0,8,0,5,6,0,12,10,7,2] [] Required := by
  refine splitGap ?_ step135547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135548⟩, step135549⟩, True.intro⟩, step135550⟩, True.intro⟩, True.intro⟩, step135551⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52678 : Forces 14 118 12 [1,3,0,0,8,0,5,6,0,0,10,7,2] [] Required := by
  refine splitGap ?_ step91969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91970⟩, step91971⟩, True.intro⟩, step91972⟩, True.intro⟩, True.intro⟩, step91973⟩, step91974⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28536 : Forces 14 118 11 [1,3,0,0,8,0,5,6,0,0,10,7,2] [] Required := by
  refine advance 6 8 ?_ step52678
  decide +kernel

theorem step15153 : Forces 14 118 10 [1,3,0,0,8,0,5,6,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step28530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28531⟩, step28532⟩, True.intro⟩, step28533⟩, True.intro⟩, True.intro⟩, step28534⟩, step28535⟩, step28536⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7318 : Forces 14 118 9 [1,3,0,0,8,0,5,6,0,0,0,7,2] [] Required := by
  refine advance 11 13 ?_ step15153
  decide +kernel

theorem step7319 : Forces 14 118 9 [1,3,0,0,0,8,5,6,0,0,0,7,2] [] Required := by
  refine priced 9999 [(183,p 0xdb6b94940a49c524c44d24418820c2),(639,p 0xdb6a94940949c4a4c44d24418820c2),(228,p 0xdb2a94940949c4a4c44d24418820c2),(92,p 0x6d954a4a04a4e44d24418820c2),(456,p 0x6d954a4a04a4e3cd24418820c2),(91,p 0x36caa4a503cd1c318818c2),(137,p 0x1b5c94a479218c6)] ?_
  decide +kernel

theorem step7320 : Forces 14 118 9 [1,3,0,0,0,0,5,6,8,0,0,7,2] [] Required := by
  refine priced 100 [(1,p 0xdb66a92354816a3954d134518828c2),(1,p 0xdb66a922d4816a3934d12c518828c2),(6,p 0xdb662922d4814a39344f2c518828c2),(1,p 0x6d7294914a41134b24418820c2),(3,p 0x36a94a49134b24318818c2),(3,p 0xd94a50f2c91c318818c2)] ?_
  decide +kernel

theorem step7321 : Forces 14 118 9 [1,3,0,0,0,0,5,6,0,8,0,7,2] [] Required := by
  refine priced 7 [(1,p 0xd9ab517292814939144d2c418820c2)] ?_
  decide +kernel

theorem step28537 : Forces 14 118 11 [1,3,0,0,0,0,5,6,0,0,8,7,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d2814939344f34518828c2),(2,p 0x6d529281293913cd24418820c2),(2,p 0x2a992940f3491c318818c2)] ?_
  decide +kernel

theorem step28538 : Forces 14 118 11 [1,3,10,0,0,0,5,6,0,0,8,7,2] [] Required := by
  refine priced 1 [(1,p 0xa9294863182108)] ?_
  decide +kernel

theorem step91975 : Forces 14 118 13 [1,3,0,10,0,0,5,6,0,0,8,7,2] [12] Required := by
  refine priced 58 [(4,p 0x36d96940a49c9a2394834518828c2),(2,p 0x36a94940949c89e314824418820c2),(2,p 0x55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step91976 : Forces 14 118 13 [1,3,12,10,0,0,5,6,0,0,8,7,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step135552 : Forces 14 118 14 [1,3,0,10,12,0,5,6,0,0,8,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step135553 : Forces 14 118 14 [1,3,13,10,12,0,5,6,0,0,8,7,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step162150 : Forces 14 118 15 [1,3,0,10,12,13,5,6,0,0,8,7,2] [14] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step162151 : Forces 14 118 15 [1,3,14,10,12,13,5,6,0,0,8,7,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step162152 : Forces 14 118 15 [1,3,0,10,12,13,5,6,14,0,8,7,2] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step162153 : Forces 14 118 15 [1,3,0,10,12,13,5,6,0,14,8,7,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step135554 : Forces 14 118 14 [1,3,0,10,12,13,5,6,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step162150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162151⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162152⟩, step162153⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162154 : Forces 14 118 15 [1,3,0,10,12,0,5,6,13,0,8,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step162155 : Forces 14 118 15 [1,3,14,10,12,0,5,6,13,0,8,7,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step162156 : Forces 14 118 15 [1,3,0,10,12,14,5,6,13,0,8,7,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step162157 : Forces 14 118 15 [1,3,0,10,12,0,5,6,13,14,8,7,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step135555 : Forces 14 118 14 [1,3,0,10,12,0,5,6,13,0,8,7,2] [] Required := by
  refine splitGap ?_ step162154 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162155⟩, True.intro⟩, True.intro⟩, step162156⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162157⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162158 : Forces 14 118 15 [1,3,0,10,12,0,5,6,0,13,8,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step162159 : Forces 14 118 15 [1,3,14,10,12,0,5,6,0,13,8,7,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step181119 : Forces 14 118 17 [1,3,0,10,12,14,5,6,0,13,8,7,2] [16] Required := by
  refine priced 58 [(4,p 0xd96940a49c4a4c34518828c2),(2,p 0x54a4a04a4e24418820c2),(2,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step181120 : Forces 14 118 17 [1,3,16,10,12,14,5,6,0,13,8,7,2] [] Required := by
  refine collision 0 4 9 13 30 ?_
  decide +kernel

theorem step181121 : Forces 14 118 17 [1,3,0,10,12,14,5,6,16,13,8,7,2] [] Required := by
  refine collision 4 8 8 11 37 ?_
  decide +kernel

theorem step174290 : Forces 14 118 16 [1,3,0,10,12,14,5,6,0,13,8,7,2] [] Required := by
  refine splitGap ?_ step181119 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181120⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181121⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162160 : Forces 14 118 15 [1,3,0,10,12,14,5,6,0,13,8,7,2] [] Required := by
  refine advance 10 12 ?_ step174290
  decide +kernel

theorem step162161 : Forces 14 118 15 [1,3,0,10,12,0,5,6,14,13,8,7,2] [] Required := by
  refine priced 9999 [(833,p 0x4c831441882c518828c2),(834,p 0x398c1c318818c2)] ?_
  decide +kernel

theorem step135556 : Forces 14 118 14 [1,3,0,10,12,0,5,6,0,13,8,7,2] [] Required := by
  refine splitGap ?_ step162158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162159⟩, True.intro⟩, True.intro⟩, step162160⟩, True.intro⟩, True.intro⟩, step162161⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91977 : Forces 14 118 13 [1,3,0,10,12,0,5,6,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step135552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135553⟩, True.intro⟩, True.intro⟩, step135554⟩, True.intro⟩, True.intro⟩, step135555⟩, step135556⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91978 : Forces 14 118 13 [1,3,0,10,0,12,5,6,0,0,8,7,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step135557 : Forces 14 118 14 [1,3,0,10,0,0,5,6,12,0,8,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step135558 : Forces 14 118 14 [1,3,13,10,0,0,5,6,12,0,8,7,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step135559 : Forces 14 118 14 [1,3,0,10,13,0,5,6,12,0,8,7,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step135560 : Forces 14 118 14 [1,3,0,10,0,13,5,6,12,0,8,7,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step135561 : Forces 14 118 14 [1,3,0,10,0,0,5,6,12,13,8,7,2] [] Required := by
  refine priced 58 [(4,p 0x9a2394834518828c2),(2,p 0x89e314824418820c2),(2,p 0x1e314a1c318818c2)] ?_
  decide +kernel

theorem step91979 : Forces 14 118 13 [1,3,0,10,0,0,5,6,12,0,8,7,2] [] Required := by
  refine splitGap ?_ step135557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135558⟩, True.intro⟩, step135559⟩, step135560⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135561⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91980 : Forces 14 118 13 [1,3,0,10,0,0,5,6,0,12,8,7,2] [] Required := by
  refine priced 33 [(1,p 0xd98940b49c9a241482c518828c2),(4,p 0xa94940949c89e294824418820c2),(3,p 0x1a294a)] ?_
  decide +kernel

theorem step52679 : Forces 14 118 12 [1,3,0,10,0,0,5,6,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step91975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91976⟩, True.intro⟩, step91977⟩, step91978⟩, True.intro⟩, True.intro⟩, step91979⟩, step91980⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28539 : Forces 14 118 11 [1,3,0,10,0,0,5,6,0,0,8,7,2] [] Required := by
  refine advance 6 8 ?_ step52679
  decide +kernel

theorem step91981 : Forces 14 118 13 [1,3,0,0,10,0,5,6,0,0,8,7,2] [12] Required := by
  refine priced 58 [(4,p 0x36d96940a49c990628f34518828c2),(2,p 0x36a94940949c88e628d24418820c2),(2,p 0x154c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step91982 : Forces 14 118 13 [1,3,12,0,10,0,5,6,0,0,8,7,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step135562 : Forces 14 118 14 [1,3,0,12,10,0,5,6,0,0,8,7,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step135563 : Forces 14 118 14 [1,3,13,12,10,0,5,6,0,0,8,7,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step162162 : Forces 14 118 15 [1,3,0,12,10,13,5,6,0,0,8,7,2] [14] Required := by
  refine priced 58 [(4,p 0x36d96940a49c4a4c34518828c2),(2,p 0x1b54a4a04a4e24418820c2),(2,p 0xaa64a501c318818c2)] ?_
  decide +kernel

theorem step162163 : Forces 14 118 15 [1,3,14,12,10,13,5,6,0,0,8,7,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step162164 : Forces 14 118 15 [1,3,0,12,10,13,5,6,14,0,8,7,2] [] Required := by
  refine priced 10000 [(3333,p 0x5a941c318818c2),(3334,p 0x5294)] ?_
  decide +kernel

theorem step162165 : Forces 14 118 15 [1,3,0,12,10,13,5,6,0,14,8,7,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step135564 : Forces 14 118 14 [1,3,0,12,10,13,5,6,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step162162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162163⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162164⟩, step162165⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162166 : Forces 14 118 15 [1,3,0,12,10,0,5,6,13,0,8,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step162167 : Forces 14 118 15 [1,3,14,12,10,0,5,6,13,0,8,7,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step162168 : Forces 14 118 15 [1,3,0,12,10,14,5,6,13,0,8,7,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step162169 : Forces 14 118 15 [1,3,0,12,10,0,5,6,13,14,8,7,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step135565 : Forces 14 118 14 [1,3,0,12,10,0,5,6,13,0,8,7,2] [] Required := by
  refine splitGap ?_ step162166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162167⟩, True.intro⟩, True.intro⟩, step162168⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162169⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162170 : Forces 14 118 15 [1,3,0,12,10,0,5,6,0,13,8,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step162171 : Forces 14 118 15 [1,3,14,12,10,0,5,6,0,13,8,7,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step181122 : Forces 14 118 17 [1,3,0,12,10,14,5,6,0,13,8,7,2] [16] Required := by
  refine priced 58 [(4,p 0xd96940a49c4a4c34518828c2),(2,p 0x54a4a04a4e24418820c2),(2,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step181123 : Forces 14 118 17 [1,3,16,12,10,14,5,6,0,13,8,7,2] [] Required := by
  refine collision 2 4 9 12 28 ?_
  decide +kernel

theorem step181124 : Forces 14 118 17 [1,3,0,12,10,14,5,6,16,13,8,7,2] [] Required := by
  refine collision 4 7 8 10 29 ?_
  decide +kernel

theorem step174291 : Forces 14 118 16 [1,3,0,12,10,14,5,6,0,13,8,7,2] [] Required := by
  refine splitGap ?_ step181122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181123⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181124⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162172 : Forces 14 118 15 [1,3,0,12,10,14,5,6,0,13,8,7,2] [] Required := by
  refine advance 10 12 ?_ step174291
  decide +kernel

theorem step162173 : Forces 14 118 15 [1,3,0,12,10,0,5,6,14,13,8,7,2] [] Required := by
  refine priced 9999 [(833,p 0x4c831441882c518828c2),(834,p 0x398c1c318818c2)] ?_
  decide +kernel

theorem step135566 : Forces 14 118 14 [1,3,0,12,10,0,5,6,0,13,8,7,2] [] Required := by
  refine splitGap ?_ step162170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162171⟩, True.intro⟩, True.intro⟩, step162172⟩, True.intro⟩, True.intro⟩, step162173⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91983 : Forces 14 118 13 [1,3,0,12,10,0,5,6,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step135562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135563⟩, True.intro⟩, True.intro⟩, step135564⟩, True.intro⟩, True.intro⟩, step135565⟩, step135566⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step91984 : Forces 14 118 13 [1,3,0,0,10,12,5,6,0,0,8,7,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step91985 : Forces 14 118 13 [1,3,0,0,10,0,5,6,12,0,8,7,2] [] Required := by
  refine priced 9999 [(476,p 0x1b354918a40b51c99262912c518828c2),(476,p 0xb52888c628b1c318818c2),(1429,p 0x2d4a0e630b1c318818c2)] ?_
  decide +kernel

theorem step135567 : Forces 14 118 14 [1,3,0,0,10,0,5,6,0,12,8,7,2] [13] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step135568 : Forces 14 118 14 [1,3,13,0,10,0,5,6,0,12,8,7,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step162174 : Forces 14 118 15 [1,3,0,13,10,0,5,6,0,12,8,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step162175 : Forces 14 118 15 [1,3,14,13,10,0,5,6,0,12,8,7,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step162176 : Forces 14 118 15 [1,3,0,13,10,14,5,6,0,12,8,7,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step162177 : Forces 14 118 15 [1,3,0,13,10,0,5,6,14,12,8,7,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step135569 : Forces 14 118 14 [1,3,0,13,10,0,5,6,0,12,8,7,2] [] Required := by
  refine splitGap ?_ step162174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162175⟩, True.intro⟩, True.intro⟩, step162176⟩, True.intro⟩, True.intro⟩, step162177⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135570 : Forces 14 118 14 [1,3,0,0,10,13,5,6,0,12,8,7,2] [] Required := by
  refine priced 9 [(1,p 0x15292812938d24418820c2),(1,p 0x15252812938b1c318818c2)] ?_
  decide +kernel

theorem step135571 : Forces 14 118 14 [1,3,0,0,10,0,5,6,13,12,8,7,2] [] Required := by
  refine priced 58 [(4,p 0x990628f34518828c2),(2,p 0x88e628d24418820c2),(2,p 0x78c62891c318818c2)] ?_
  decide +kernel

theorem step91986 : Forces 14 118 13 [1,3,0,0,10,0,5,6,0,12,8,7,2] [] Required := by
  refine splitGap ?_ step135567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135568⟩, step135569⟩, True.intro⟩, step135570⟩, True.intro⟩, True.intro⟩, step135571⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52680 : Forces 14 118 12 [1,3,0,0,10,0,5,6,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step91981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step91982⟩, step91983⟩, True.intro⟩, step91984⟩, True.intro⟩, True.intro⟩, step91985⟩, step91986⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28540 : Forces 14 118 11 [1,3,0,0,10,0,5,6,0,0,8,7,2] [] Required := by
  refine advance 6 8 ?_ step52680
  decide +kernel

theorem step28541 : Forces 14 118 11 [1,3,0,0,0,10,5,6,0,0,8,7,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step28542 : Forces 14 118 11 [1,3,0,0,0,0,5,6,10,0,8,7,2] [] Required := by
  refine priced 9999 [(476,p 0x366a9235481aa3954d12c518828c2),(476,p 0x14a50f3491c318818c2),(1429,p 0x14a50f2c91c318818c2),(2857,p 0x2108)] ?_
  decide +kernel

theorem step28543 : Forces 14 118 11 [1,3,0,0,0,0,5,6,0,10,8,7,2] [] Required := by
  refine priced 4 [(1,p 0x15252812939134b24318818c2),(1,p 0x162108)] ?_
  decide +kernel

theorem step15154 : Forces 14 118 10 [1,3,0,0,0,0,5,6,0,0,8,7,2] [] Required := by
  refine splitGap ?_ step28537 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28538⟩, step28539⟩, step28540⟩, step28541⟩, True.intro⟩, True.intro⟩, step28542⟩, step28543⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7322 : Forces 14 118 9 [1,3,0,0,0,0,5,6,0,0,8,7,2] [] Required := by
  refine advance 11 13 ?_ step15154
  decide +kernel

theorem step3182 : Forces 14 118 8 [1,3,0,0,0,0,5,6,0,0,0,7,2] [] Required := by
  refine splitGap ?_ step7315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7316⟩, step7317⟩, step7318⟩, step7319⟩, True.intro⟩, True.intro⟩, step7320⟩, step7321⟩, step7322⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3183 : Forces 14 118 8 [1,3,0,0,0,0,5,0,6,0,0,0,2] [7] Required := by
  refine priced 58 [(4,p 0x6db6cd524b94839344f34518828c2),(2,p 0x6db6ca524a9283913cd24418820c2),(2,p 0x1b6ca528990838f3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step7323 : Forces 14 118 9 [1,3,7,0,0,0,5,0,6,0,0,0,2] [8] Required := by
  refine priced 58 [(4,p 0x36db66a925ca41c9a278c41852082902),(2,p 0x36db6529254941c89e68841842082102),(2,p 0xdb652944c841c79a2108),(3,p 0x6b18)] ?_
  decide +kernel

theorem step7324 : Forces 14 118 9 [1,3,7,8,0,0,5,0,6,0,0,0,2] [] Required := by
  refine priced 9998 [(771,p 0x1b6db35492e520e4d11ca40c51852882942),(143,p 0x36db2629254941c99e3148),(57,p 0x36daa52924c941c79a2948),(39,p 0xdb6a94a49321071e314a),(228,p 0x36d94a51321071e314a),(57,p 0x36d94a51321071e294a),(38,p 0xdb6529425081e294a),(5,p 0xd9ab589420398c),(5,p 0x6cd5ac318c),(109,p 0xc630318c)] ?_
  decide +kernel

theorem step7325 : Forces 14 118 9 [1,3,7,0,8,0,5,0,6,0,0,0,2] [] Required := by
  refine priced 9998 [(217,p 0x1b6db35492e520e4c931478c41852082902),(435,p 0x1b6db35492a520e4c831478a41852082902),(218,p 0x1b6d72d49264a0e3c731458841842082102),(434,p 0x1b6d72949264a0e3c731458841842082102),(1087,p 0x36b94a508420318c)] ?_
  decide +kernel

theorem step7326 : Forces 14 118 9 [1,3,7,0,0,8,5,0,6,0,0,0,2] [] Required := by
  refine priced 9999 [(519,p 0x1b6db35492e520e25062278c41852082902),(27,p 0x1b6db35492a520e25061e58841842082102),(820,p 0x1b6d72949264a0e21061e58841842082102),(55,p 0xdb6b94a49321071e2108),(328,p 0xdaea94a488420294a),(409,p 0x1b5ca528294a),(328,p 0xdae5294)] ?_
  decide +kernel

theorem step7327 : Forces 14 118 9 [1,3,7,0,0,0,5,8,6,0,0,0,2] [] Required := by
  refine priced 10001 [(98,p 0x1b6db354916a40b51caa678a41852082902),(392,p 0x1b6db314916a40a51caa668a41852082902),(392,p 0x6db5ca52489a58841842082102),(294,p 0x6db5ca52489658841842082102),(197,p 0x6db5ca52479658841842082102),(392,p 0x6db54a5247962108),(294,p 0x6d754a5247962108),(392,p 0x1b5ca5287962108)] ?_
  decide +kernel

theorem step7328 : Forces 14 118 9 [1,3,7,0,0,0,5,0,6,8,0,0,2] [] Required := by
  refine priced 10001 [(426,p 0x1b6cd5a86ad25ca41caa278c41852082902),(212,p 0x1b6cd5a86ad25ca41c9a278c41852082902),(213,p 0x1b6cd5a86ad254a41c9a268a41852082902),(213,p 0x1b6cd5a85ad254941c89e58841842082102),(213,p 0x1b2d6b1e294a),(744,p 0x6b18)] ?_
  decide +kernel

theorem step7329 : Forces 14 118 9 [1,3,7,0,0,0,5,0,6,0,8,0,2] [] Required := by
  refine priced 10002 [(116,p 0x1b358b366a925ca41c9a678e41862083102),(175,p 0x1b358b366a925ca41c9a268a41852082902),(1221,p 0x1b358b2e5a924c941c79e58841842082102),(610,p 0x1b358b2e52924c841c79a2108),(87,p 0x6cd62c52944c841c79a2108)] ?_
  decide +kernel

theorem step7330 : Forces 14 118 9 [1,3,7,0,0,0,5,0,6,0,0,8,2] [] Required := by
  refine collision 1 3 11 13 10 ?_
  decide +kernel

theorem step3184 : Forces 14 118 8 [1,3,7,0,0,0,5,0,6,0,0,0,2] [] Required := by
  refine splitGap ?_ step7323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step7324⟩, step7325⟩, step7326⟩, True.intro⟩, step7327⟩, True.intro⟩, step7328⟩, step7329⟩, step7330⟩, True.intro⟩
  decide +kernel

end Pure14L118
