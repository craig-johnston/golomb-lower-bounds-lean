import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step46199 : Forces 13 101 9 [3,1,0,6,0,5,0,0,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e62239482c518828c2),(1,p 0xc98b5194d320e61e314824418820c2),(1,p 0xc98b5134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step46200 : Forces 13 101 9 [3,1,8,6,0,5,0,0,0,7,0,2] [] Required := by
  refine priced 10000 [(48,p 0x64c5a8cb2b94731320a41051862883142),(104,p 0x64c5a8cb2b9473131ca40e51862883142),(48,p 0x64c5a8cb2b9473111ca40e51862883142),(19,p 0x64c5a8cb2b9073111ca40e51852882942),(200,p 0x64c5a8cb2b90731118a40c51852882942),(200,p 0x64c5a8cb2a90731118a40c51852882942),(19,p 0x64c5a8caea90731118a40c51852882942),(19,p 0x64c5a8cae890730f18a40a51852882942),(57,p 0x19316a32ba241cc3c52902946),(38,p 0x19316a32aa241cc3c52902946),(19,p 0x19316a2aaa241cc3452902946),(915,p 0x3262d4551447398314a)] ?_
  decide +kernel

theorem step46201 : Forces 13 101 9 [3,1,0,6,8,5,0,0,0,7,0,2] [] Required := by
  refine priced 10000 [(714,p 0x64c5a8cb2a92730839441c834618830c2),(179,p 0x64c5a8caa890730739439c82c518820c2),(536,p 0x19316a2a89e39cc)] ?_
  decide +kernel

theorem step94785 : Forces 13 101 10 [3,1,0,6,0,5,8,0,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step94786 : Forces 13 101 10 [3,1,9,6,0,5,8,0,0,7,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step94787 : Forces 13 101 10 [3,1,0,6,9,5,8,0,0,7,0,2] [] Required := by
  refine priced 33 [(1,p 0x3262d46592907148308414420834618828c2),(2,p 0x19316a32a928388418420a2c518820c2),(1,p 0xc98b51954941c420c24418820c2)] ?_
  decide +kernel

theorem step159169 : Forces 13 101 11 [3,1,0,6,0,5,8,9,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step159170 : Forces 13 101 11 [3,1,10,6,0,5,8,9,0,7,0,2] [] Required := by
  refine collision 1 4 6 8 17 ?_
  decide +kernel

theorem step159171 : Forces 13 101 11 [3,1,0,6,10,5,8,9,0,7,0,2] [] Required := by
  refine priced 10003 [(455,p 0x64c5a8c98940a49c4a4c2c518828c2),(227,p 0x3262d464a4a04a4e2c518820c2),(227,p 0x3262d464a4a04a4e24418820c2),(455,p 0x19316a2e4a5024418820c2),(1363,p 0x5ad6)] ?_
  decide +kernel

theorem step159172 : Forces 13 101 11 [3,1,0,6,0,5,8,9,10,7,0,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step159173 : Forces 13 101 11 [3,1,0,6,0,5,8,9,0,7,10,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step94788 : Forces 13 101 10 [3,1,0,6,0,5,8,9,0,7,0,2] [] Required := by
  refine splitGap ?_ step159169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159170⟩, True.intro⟩, step159171⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159172⟩, True.intro⟩, step159173⟩, True.intro⟩
  decide +kernel

theorem step94789 : Forces 13 101 10 [3,1,0,6,0,5,8,0,9,7,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step159174 : Forces 13 101 11 [3,1,0,6,0,5,8,0,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step159175 : Forces 13 101 11 [3,1,10,6,0,5,8,0,0,7,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step159176 : Forces 13 101 11 [3,1,0,6,10,5,8,0,0,7,9,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step159177 : Forces 13 101 11 [3,1,0,6,0,5,8,10,0,7,9,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step159178 : Forces 13 101 11 [3,1,0,6,0,5,8,0,10,7,9,2] [] Required := by
  refine priced 11 [(1,p 0x2a4a0e21061e394824418820c2),(1,p 0x264a0e21061e314824418818c2)] ?_
  decide +kernel

theorem step94790 : Forces 13 101 10 [3,1,0,6,0,5,8,0,0,7,9,2] [] Required := by
  refine splitGap ?_ step159174 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159175⟩, True.intro⟩, step159176⟩, True.intro⟩, True.intro⟩, step159177⟩, step159178⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46202 : Forces 13 101 9 [3,1,0,6,0,5,8,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step94785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94786⟩, True.intro⟩, step94787⟩, True.intro⟩, True.intro⟩, step94788⟩, step94789⟩, True.intro⟩, step94790⟩, True.intro⟩
  decide +kernel

theorem step94791 : Forces 13 101 10 [3,1,0,6,0,5,0,8,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step94792 : Forces 13 101 10 [3,1,9,6,0,5,0,8,0,7,0,2] [] Required := by
  refine priced 9998 [(45,p 0x3262d464c4a0b96731320a40e51862883142),(128,p 0x3262d464c4a0b96731120a40c51862883142),(45,p 0x3262d464c4a0a9473111ca40c51862883142),(21,p 0xc98b51931282241cc4472903146),(12,p 0x64c5a8c98941120e6223148),(145,p 0x64c5a8c98941120e61e3148),(160,p 0x64c5a8c94941120e61e3148),(780,p 0x64c5a8b94941120e61e3148),(20,p 0x64c5a8b92941120e61e3148),(140,p 0x19316a16949120e61e3148),(66,p 0x64c5a84a52448398314a),(140,p 0x64c5a84a523c7398314a)] ?_
  decide +kernel

theorem step94793 : Forces 13 101 10 [3,1,0,6,9,5,0,8,0,7,0,2] [] Required := by
  refine priced 9997 [(476,p 0x3262d464c4a0a92730839441c834618830c2),(476,p 0x3262d464c4a0992730839439c82c518828c2),(477,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step159179 : Forces 13 101 11 [3,1,0,6,0,5,9,8,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step159180 : Forces 13 101 11 [3,1,10,6,0,5,9,8,0,7,0,2] [] Required := by
  refine collision 1 4 6 8 17 ?_
  decide +kernel

theorem step159181 : Forces 13 101 11 [3,1,0,6,10,5,9,8,0,7,0,2] [] Required := by
  refine priced 10003 [(455,p 0x64c5a8c98940a49c4a4c2c518828c2),(227,p 0x3262d464a4a04a4e2c518820c2),(227,p 0x3262d464a4a04a4e24418820c2),(455,p 0x19316a2e4a5024418820c2),(1363,p 0x5ad6)] ?_
  decide +kernel

theorem step159182 : Forces 13 101 11 [3,1,0,6,0,5,9,8,10,7,0,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step159183 : Forces 13 101 11 [3,1,0,6,0,5,9,8,0,7,10,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step94794 : Forces 13 101 10 [3,1,0,6,0,5,9,8,0,7,0,2] [] Required := by
  refine splitGap ?_ step159179 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159180⟩, True.intro⟩, step159181⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159182⟩, True.intro⟩, step159183⟩, True.intro⟩
  decide +kernel

theorem step94795 : Forces 13 101 10 [3,1,0,6,0,5,0,8,9,7,0,2] [] Required := by
  refine priced 10002 [(156,p 0x3262d4316918b41528e622414834618830c2),(157,p 0x3262d4316918b41528e622414834618828c2),(156,p 0x3262d4316918b41524e622394834618828c2),(781,p 0x3262d4316916b41320e61e314824418820c2)] ?_
  decide +kernel

theorem step159184 : Forces 13 101 11 [3,1,0,6,0,5,0,8,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step159185 : Forces 13 101 11 [3,1,10,6,0,5,0,8,0,7,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step159186 : Forces 13 101 11 [3,1,0,6,10,5,0,8,0,7,9,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step159187 : Forces 13 101 11 [3,1,0,6,0,5,10,8,0,7,9,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step159188 : Forces 13 101 11 [3,1,0,6,0,5,0,8,10,7,9,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step94796 : Forces 13 101 10 [3,1,0,6,0,5,0,8,0,7,9,2] [] Required := by
  refine splitGap ?_ step159184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159185⟩, True.intro⟩, step159186⟩, True.intro⟩, step159187⟩, True.intro⟩, step159188⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46203 : Forces 13 101 9 [3,1,0,6,0,5,0,8,0,7,0,2] [] Required := by
  refine splitGap ?_ step94791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94792⟩, True.intro⟩, step94793⟩, True.intro⟩, step94794⟩, True.intro⟩, step94795⟩, True.intro⟩, step94796⟩, True.intro⟩
  decide +kernel

theorem step94797 : Forces 13 101 10 [3,1,0,6,0,5,0,0,8,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d265324e62239482c518828c2),(1,p 0x64c5a862d24d320e61e314824418820c2),(1,p 0x3262d44d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step94798 : Forces 13 101 10 [3,1,9,6,0,5,0,0,8,7,0,2] [] Required := by
  refine collision 2 4 8 10 15 ?_
  decide +kernel

theorem step94799 : Forces 13 101 10 [3,1,0,6,9,5,0,0,8,7,0,2] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step94800 : Forces 13 101 10 [3,1,0,6,0,5,9,0,8,7,0,2] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step94801 : Forces 13 101 10 [3,1,0,6,0,5,0,9,8,7,0,2] [] Required := by
  refine priced 10002 [(156,p 0x3262d4316918b41528e622414834618830c2),(157,p 0x3262d4316918b41528e622414834618828c2),(156,p 0x3262d4316918b41524e622394834618828c2),(781,p 0x3262d4316916b41320e61e314824418820c2)] ?_
  decide +kernel

theorem step159189 : Forces 13 101 11 [3,1,0,6,0,5,0,0,8,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step159190 : Forces 13 101 11 [3,1,10,6,0,5,0,0,8,7,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step159191 : Forces 13 101 11 [3,1,0,6,10,5,0,0,8,7,9,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step159192 : Forces 13 101 11 [3,1,0,6,0,5,10,0,8,7,9,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step159193 : Forces 13 101 11 [3,1,0,6,0,5,0,10,8,7,9,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step94802 : Forces 13 101 10 [3,1,0,6,0,5,0,0,8,7,9,2] [] Required := by
  refine splitGap ?_ step159189 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159190⟩, True.intro⟩, step159191⟩, True.intro⟩, step159192⟩, step159193⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step46204 : Forces 13 101 9 [3,1,0,6,0,5,0,0,8,7,0,2] [] Required := by
  refine splitGap ?_ step94797 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94798⟩, True.intro⟩, step94799⟩, True.intro⟩, step94800⟩, step94801⟩, True.intro⟩, True.intro⟩, step94802⟩, True.intro⟩
  decide +kernel

theorem step94803 : Forces 13 101 10 [3,1,0,6,0,5,0,0,0,7,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step94804 : Forces 13 101 10 [3,1,9,6,0,5,0,0,0,7,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step94805 : Forces 13 101 10 [3,1,0,6,9,5,0,0,0,7,8,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step243180 : Forces 13 101 12 [3,1,0,6,0,5,9,0,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step243181 : Forces 13 101 12 [3,1,11,6,0,5,9,0,0,7,8,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step243182 : Forces 13 101 12 [3,1,0,6,11,5,9,0,0,7,8,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step338927 : Forces 13 101 13 [3,1,0,6,0,5,9,11,0,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step338928 : Forces 13 101 13 [3,1,12,6,0,5,9,11,0,7,8,2] [] Required := by
  refine priced 16 [(1,p 0x3262503462902946),(4,p 0x4c94a0314a),(3,p 0x294a)] ?_
  decide +kernel

theorem step338929 : Forces 13 101 13 [3,1,0,6,12,5,9,11,0,7,8,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step338930 : Forces 13 101 13 [3,1,0,6,0,5,9,11,12,7,8,2] [] Required := by
  refine priced 6 [(1,p 0x1e394824418820c2)] ?_
  decide +kernel

theorem step243183 : Forces 13 101 12 [3,1,0,6,0,5,9,11,0,7,8,2] [] Required := by
  refine splitGap ?_ step338927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338928⟩, True.intro⟩, step338929⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338930⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243184 : Forces 13 101 12 [3,1,0,6,0,5,9,0,11,7,8,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step159194 : Forces 13 101 11 [3,1,0,6,0,5,9,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step243180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243181⟩, True.intro⟩, step243182⟩, True.intro⟩, True.intro⟩, step243183⟩, step243184⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94806 : Forces 13 101 10 [3,1,0,6,0,5,9,0,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step159194
  decide +kernel

theorem step243185 : Forces 13 101 12 [3,1,0,6,0,5,0,9,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step243186 : Forces 13 101 12 [3,1,11,6,0,5,0,9,0,7,8,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step243187 : Forces 13 101 12 [3,1,0,6,11,5,0,9,0,7,8,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step338931 : Forces 13 101 13 [3,1,0,6,0,5,11,9,0,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step338932 : Forces 13 101 13 [3,1,12,6,0,5,11,9,0,7,8,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step338933 : Forces 13 101 13 [3,1,0,6,12,5,11,9,0,7,8,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step398382 : Forces 13 101 14 [3,1,0,6,0,5,11,9,12,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step398383 : Forces 13 101 14 [3,1,13,6,0,5,11,9,12,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step398384 : Forces 13 101 14 [3,1,0,6,13,5,11,9,12,7,8,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step338934 : Forces 13 101 13 [3,1,0,6,0,5,11,9,12,7,8,2] [] Required := by
  refine splitGap ?_ step398382 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step398383⟩, True.intro⟩, step398384⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step243188 : Forces 13 101 12 [3,1,0,6,0,5,11,9,0,7,8,2] [] Required := by
  refine splitGap ?_ step338931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338932⟩, True.intro⟩, step338933⟩, True.intro⟩, True.intro⟩, True.intro⟩, step338934⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step338935 : Forces 13 101 13 [3,1,0,6,0,5,0,9,11,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step338936 : Forces 13 101 13 [3,1,12,6,0,5,0,9,11,7,8,2] [] Required := by
  refine collision 2 4 8 10 18 ?_
  decide +kernel

theorem step338937 : Forces 13 101 13 [3,1,0,6,12,5,0,9,11,7,8,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step338938 : Forces 13 101 13 [3,1,0,6,0,5,12,9,11,7,8,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step243189 : Forces 13 101 12 [3,1,0,6,0,5,0,9,11,7,8,2] [] Required := by
  refine splitGap ?_ step338935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step338936⟩, True.intro⟩, step338937⟩, True.intro⟩, step338938⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159195 : Forces 13 101 11 [3,1,0,6,0,5,0,9,0,7,8,2] [] Required := by
  refine splitGap ?_ step243185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243186⟩, True.intro⟩, step243187⟩, True.intro⟩, step243188⟩, True.intro⟩, step243189⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94807 : Forces 13 101 10 [3,1,0,6,0,5,0,9,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step159195
  decide +kernel

theorem step243190 : Forces 13 101 12 [3,1,0,6,0,5,0,0,9,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0x65324e62239482c518828c2),(1,p 0x4d320e61e314824418820c2),(1,p 0x4d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step243191 : Forces 13 101 12 [3,1,11,6,0,5,0,0,9,7,8,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step243192 : Forces 13 101 12 [3,1,0,6,11,5,0,0,9,7,8,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step243193 : Forces 13 101 12 [3,1,0,6,0,5,11,0,9,7,8,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step243194 : Forces 13 101 12 [3,1,0,6,0,5,0,11,9,7,8,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step159196 : Forces 13 101 11 [3,1,0,6,0,5,0,0,9,7,8,2] [] Required := by
  refine splitGap ?_ step243190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step243191⟩, True.intro⟩, step243192⟩, True.intro⟩, step243193⟩, step243194⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94808 : Forces 13 101 10 [3,1,0,6,0,5,0,0,9,7,8,2] [] Required := by
  refine advance 10 12 ?_ step159196
  decide +kernel

theorem step46205 : Forces 13 101 9 [3,1,0,6,0,5,0,0,0,7,8,2] [] Required := by
  refine splitGap ?_ step94803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94804⟩, True.intro⟩, step94805⟩, True.intro⟩, step94806⟩, step94807⟩, step94808⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20297 : Forces 13 101 8 [3,1,0,6,0,5,0,0,0,7,0,2] [] Required := by
  refine splitGap ?_ step46199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46200⟩, True.intro⟩, step46201⟩, True.intro⟩, step46202⟩, step46203⟩, step46204⟩, True.intro⟩, step46205⟩, True.intro⟩
  decide +kernel

end Pure13L101
