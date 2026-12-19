import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step38750 : Forces 13 101 9 [1,4,0,6,0,0,0,3,7,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb262923148269a239482c518828c2),(1,p 0x65931492689e314824418820c2),(1,p 0x19314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step38751 : Forces 13 101 9 [1,4,8,6,0,0,0,3,7,0,0,2] [] Required := by
  refine priced 9998 [(256,p 0x659314918a41555320a40c51862883142),(641,p 0x659314918a4134cd18a40a51852882942),(1411,p 0x64a52889a294a)] ?_
  decide +kernel

theorem step38752 : Forces 13 101 9 [1,4,0,6,8,0,0,3,7,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x659314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step81198 : Forces 13 101 10 [1,4,0,6,0,8,0,3,7,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314918a41324e62239482c518828c2),(1,p 0x32c98a49320e61e314824418820c2),(1,p 0xc98a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step81199 : Forces 13 101 10 [1,4,9,6,0,8,0,3,7,0,0,2] [] Required := by
  refine priced 5 [(1,p 0xcb2529229482641cc3462902946)] ?_
  decide +kernel

theorem step81200 : Forces 13 101 10 [1,4,0,6,9,8,0,3,7,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x32c98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step81201 : Forces 13 101 10 [1,4,0,6,0,8,9,3,7,0,0,2] [] Required := by
  refine priced 10001 [(357,p 0x32c98a48c520628e294626494834618830c2),(143,p 0x1964c524629029472239482c418820c2),(786,p 0xcb2529229481a314824418820c2),(1071,p 0x62d6)] ?_
  decide +kernel

theorem step81202 : Forces 13 101 10 [1,4,0,6,0,8,0,3,7,9,0,2] [] Required := by
  refine priced 9999 [(53,p 0x3262d4316918b41930e62a494834518828c2),(692,p 0x3262d4316918b41324e62239482c518828c2),(372,p 0x3262d4316918b41324e61a31482c418820c2),(106,p 0x3262d4316918b41320e61a314824418820c2)] ?_
  decide +kernel

theorem step312884 : Forces 13 101 13 [1,4,0,6,0,8,0,3,7,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step383630 : Forces 13 101 14 [1,4,12,6,0,8,0,3,7,0,9,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step383631 : Forces 13 101 14 [1,4,12,6,13,8,0,3,7,0,9,2] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520992730939439c8),(555,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step383632 : Forces 13 101 14 [1,4,12,6,0,8,13,3,7,0,9,2] [] Required := by
  refine collision 0 4 6 9 23 ?_
  decide +kernel

theorem step383633 : Forces 13 101 14 [1,4,12,6,0,8,0,3,7,13,9,2] [] Required := by
  refine collision 1 4 9 11 22 ?_
  decide +kernel

theorem step312885 : Forces 13 101 13 [1,4,12,6,0,8,0,3,7,0,9,2] [] Required := by
  refine splitGap ?_ step383630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383631⟩, True.intro⟩, step383632⟩, True.intro⟩, True.intro⟩, step383633⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312886 : Forces 13 101 13 [1,4,0,6,12,8,0,3,7,0,9,2] [] Required := by
  refine priced 50 [(1,p 0xc98a48c520a92730939441c834618830c2),(2,p 0xc98a48c520a92730839439c834518828c2),(2,p 0x64c524629054939841ca2c518828c2)] ?_
  decide +kernel

theorem step383634 : Forces 13 101 14 [1,4,0,6,0,8,12,3,7,0,9,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step383635 : Forces 13 101 14 [1,4,13,6,0,8,12,3,7,0,9,2] [] Required := by
  refine collision 1 4 5 8 23 ?_
  decide +kernel

theorem step383636 : Forces 13 101 14 [1,4,0,6,13,8,12,3,7,0,9,2] [] Required := by
  refine priced 13 [(1,p 0x19314918a40c51c528c34618830c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step383637 : Forces 13 101 14 [1,4,0,6,0,8,12,3,7,13,9,2] [] Required := by
  refine collision 6 9 9 11 22 ?_
  decide +kernel

theorem step312887 : Forces 13 101 13 [1,4,0,6,0,8,12,3,7,0,9,2] [] Required := by
  refine splitGap ?_ step383634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383635⟩, True.intro⟩, step383636⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383637⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312888 : Forces 13 101 13 [1,4,0,6,0,8,0,3,7,12,9,2] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step219707 : Forces 13 101 12 [1,4,0,6,0,8,0,3,7,0,9,2] [] Required := by
  refine splitGap ?_ step312884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312885⟩, True.intro⟩, step312886⟩, True.intro⟩, step312887⟩, True.intro⟩, True.intro⟩, step312888⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141810 : Forces 13 101 11 [1,4,0,6,0,8,0,3,7,0,9,2] [] Required := by
  refine advance 10 12 ?_ step219707
  decide +kernel

theorem step81203 : Forces 13 101 10 [1,4,0,6,0,8,0,3,7,0,9,2] [] Required := by
  refine advance 7 9 ?_ step141810
  decide +kernel

theorem step38753 : Forces 13 101 9 [1,4,0,6,0,8,0,3,7,0,0,2] [] Required := by
  refine splitGap ?_ step81198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81199⟩, True.intro⟩, step81200⟩, True.intro⟩, step81201⟩, True.intro⟩, True.intro⟩, step81202⟩, step81203⟩, True.intro⟩
  decide +kernel

theorem step38754 : Forces 13 101 9 [1,4,0,6,0,0,8,3,7,0,0,2] [] Required := by
  refine priced 9999 [(474,p 0x659314918a40c51caa6414834518828c2),(219,p 0x659314918a40c51c9a239482c518828c2),(110,p 0x32c94a48a52099a294824418820c2),(657,p 0x64a528796294824318818c2),(1314,p 0x5ad6)] ?_
  decide +kernel

theorem step38755 : Forces 13 101 9 [1,4,0,6,0,0,0,3,7,8,0,2] [] Required := by
  refine priced 10002 [(91,p 0x64c5a862d2316832aa641482c518828c2),(545,p 0x64c5a862d23168269a239482c518828c2),(91,p 0x64c5a862d23168269a239482c418820c2),(182,p 0x64c5a862d231682689e31482c418820c2),(182,p 0x64c5a862d231682689a31482c418820c2),(182,p 0x3262d431692689a314824418820c2)] ?_
  decide +kernel

theorem step38756 : Forces 13 101 9 [1,4,0,6,0,0,0,3,7,0,8,2] [] Required := by
  refine collision 7 9 10 12 10 ?_
  decide +kernel

theorem step17415 : Forces 13 101 8 [1,4,0,6,0,0,0,3,7,0,0,2] [] Required := by
  refine splitGap ?_ step38750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38751⟩, True.intro⟩, step38752⟩, step38753⟩, step38754⟩, True.intro⟩, True.intro⟩, step38755⟩, step38756⟩, True.intro⟩
  decide +kernel

theorem step38757 : Forces 13 101 9 [1,4,0,6,0,0,0,3,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b5193128269a239482c518828c2),(1,p 0xc98b51925282689e314824418820c2),(1,p 0xc98b51325282279a29481c318818c2)] ?_
  decide +kernel

theorem step38758 : Forces 13 101 9 [1,4,8,6,0,0,0,3,0,7,0,2] [] Required := by
  refine priced 10001 [(893,p 0x64c5a8a94941344d18a40a51852882942),(536,p 0xc98b51529282689a2948),(357,p 0xc98b51529282279a2948),(178,p 0xc98b51325282279a2948),(179,p 0x3262d44c94a089e294a),(357,p 0x3262d44c94a089a294a)] ?_
  decide +kernel

theorem step81204 : Forces 13 101 10 [1,4,0,6,8,0,0,3,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831439882c518828c2),(1,p 0x64c5a8c929413447314318824418820c2),(1,p 0x3262d44c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step81205 : Forces 13 101 10 [1,4,9,6,8,0,0,3,0,7,0,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step81206 : Forces 13 101 10 [1,4,0,6,8,9,0,3,0,7,0,2] [] Required := by
  refine priced 9999 [(143,p 0x3262d464c4a0c94730939441c834618830c2),(571,p 0x3262d464c4a0a92730839441c834618830c2),(143,p 0x3262d464c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step81207 : Forces 13 101 10 [1,4,0,6,8,0,9,3,0,7,0,2] [] Required := by
  refine priced 10 [(1,p 0x3262d464c4a0524e448314418834518828c2)] ?_
  decide +kernel

theorem step81208 : Forces 13 101 10 [1,4,0,6,8,0,0,3,9,7,0,2] [] Required := by
  refine priced 9 [(1,p 0x3262d4316918b4134c831439882c518828c2)] ?_
  decide +kernel

theorem step141811 : Forces 13 101 11 [1,4,0,6,8,0,0,3,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step141812 : Forces 13 101 11 [1,4,10,6,8,0,0,3,0,7,9,2] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step141813 : Forces 13 101 11 [1,4,0,6,8,10,0,3,0,7,9,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step312889 : Forces 13 101 13 [1,4,0,6,8,0,10,3,0,7,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step312890 : Forces 13 101 13 [1,4,12,6,8,0,10,3,0,7,9,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step440060 : Forces 13 101 16 [1,4,0,6,8,12,10,3,0,7,9,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step440061 : Forces 13 101 16 [1,4,15,6,8,12,10,3,0,7,9,2] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step440062 : Forces 13 101 16 [1,4,0,6,8,12,10,3,15,7,9,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step421802 : Forces 13 101 15 [1,4,0,6,8,12,10,3,0,7,9,2] [] Required := by
  refine splitGap ?_ step440060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step440061⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step440062⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383638 : Forces 13 101 14 [1,4,0,6,8,12,10,3,0,7,9,2] [] Required := by
  refine advance 3 5 ?_ step421802
  decide +kernel

theorem step312891 : Forces 13 101 13 [1,4,0,6,8,12,10,3,0,7,9,2] [] Required := by
  refine advance 6 8 ?_ step383638
  decide +kernel

theorem step312892 : Forces 13 101 13 [1,4,0,6,8,0,10,3,12,7,9,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step219708 : Forces 13 101 12 [1,4,0,6,8,0,10,3,0,7,9,2] [] Required := by
  refine splitGap ?_ step312889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312890⟩, True.intro⟩, True.intro⟩, step312891⟩, True.intro⟩, True.intro⟩, step312892⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141814 : Forces 13 101 11 [1,4,0,6,8,0,10,3,0,7,9,2] [] Required := by
  refine advance 10 12 ?_ step219708
  decide +kernel

theorem step141815 : Forces 13 101 11 [1,4,0,6,8,0,0,3,10,7,9,2] [] Required := by
  refine priced 10002 [(471,p 0x174c8314418834518828c2),(117,p 0x1344731439882c518820c2),(118,p 0x1344731439882c418820c2),(118,p 0x13447314318824418820c2),(117,p 0x11447314318824418820c2),(353,p 0x11446314318824418820c2)] ?_
  decide +kernel

theorem step81209 : Forces 13 101 10 [1,4,0,6,8,0,0,3,0,7,9,2] [] Required := by
  refine splitGap ?_ step141811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141812⟩, True.intro⟩, True.intro⟩, step141813⟩, step141814⟩, True.intro⟩, step141815⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38759 : Forces 13 101 9 [1,4,0,6,8,0,0,3,0,7,0,2] [] Required := by
  refine splitGap ?_ step81204 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81205⟩, True.intro⟩, True.intro⟩, step81206⟩, step81207⟩, True.intro⟩, step81208⟩, True.intro⟩, step81209⟩, True.intro⟩
  decide +kernel

theorem step81210 : Forces 13 101 10 [1,4,0,6,0,8,0,3,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step81211 : Forces 13 101 10 [1,4,9,6,0,8,0,3,0,7,0,2] [] Required := by
  refine priced 10001 [(476,p 0xc98b51529282641cc3462902946),(1429,p 0xc98b51529282241cc3462902946),(476,p 0x19316a2a5250448398294a)] ?_
  decide +kernel

theorem step81212 : Forces 13 101 10 [1,4,0,6,9,8,0,3,0,7,0,2] [] Required := by
  refine priced 9999 [(143,p 0x3262d464c4a0c94730939441c834618830c2),(571,p 0x3262d464c4a0a92730839441c834618830c2),(143,p 0x3262d464c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step141816 : Forces 13 101 11 [1,4,0,6,0,8,9,3,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step141817 : Forces 13 101 11 [1,4,10,6,0,8,9,3,0,7,0,2] [] Required := by
  refine collision 1 4 5 8 20 ?_
  decide +kernel

theorem step141818 : Forces 13 101 11 [1,4,0,6,10,8,9,3,0,7,0,2] [] Required := by
  refine priced 21 [(1,p 0x64c5a8c98940a49c4a4c34618830c2),(1,p 0x64c5a8c98940949c4a4c2c518828c2)] ?_
  decide +kernel

theorem step141819 : Forces 13 101 11 [1,4,0,6,0,8,9,3,10,7,0,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step141820 : Forces 13 101 11 [1,4,0,6,0,8,9,3,0,7,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step81213 : Forces 13 101 10 [1,4,0,6,0,8,9,3,0,7,0,2] [] Required := by
  refine splitGap ?_ step141816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141817⟩, True.intro⟩, step141818⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141819⟩, True.intro⟩, step141820⟩, True.intro⟩
  decide +kernel

theorem step81214 : Forces 13 101 10 [1,4,0,6,0,8,0,3,9,7,0,2] [] Required := by
  refine priced 9999 [(53,p 0x3262d4316918b41930e62a494834518828c2),(692,p 0x3262d4316918b41324e62239482c518828c2),(372,p 0x3262d4316918b41324e61a31482c418820c2),(106,p 0x3262d4316918b41320e61a314824418820c2)] ?_
  decide +kernel

theorem step141821 : Forces 13 101 11 [1,4,0,6,0,8,0,3,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step141822 : Forces 13 101 11 [1,4,10,6,0,8,0,3,0,7,9,2] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step141823 : Forces 13 101 11 [1,4,0,6,10,8,0,3,0,7,9,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step141824 : Forces 13 101 11 [1,4,0,6,0,8,10,3,0,7,9,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step141825 : Forces 13 101 11 [1,4,0,6,0,8,0,3,10,7,9,2] [] Required := by
  refine priced 10002 [(471,p 0x1724e622414834518828c2),(117,p 0x1320e61e39482c518820c2),(118,p 0x1320e61e39482c418820c2),(118,p 0x1320e61e314824418820c2),(117,p 0x1120e61e314824418820c2),(353,p 0x1120e61a314824418820c2)] ?_
  decide +kernel

theorem step81215 : Forces 13 101 10 [1,4,0,6,0,8,0,3,0,7,9,2] [] Required := by
  refine splitGap ?_ step141821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141822⟩, True.intro⟩, step141823⟩, True.intro⟩, step141824⟩, True.intro⟩, step141825⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38760 : Forces 13 101 9 [1,4,0,6,0,8,0,3,0,7,0,2] [] Required := by
  refine splitGap ?_ step81210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81211⟩, True.intro⟩, step81212⟩, True.intro⟩, step81213⟩, True.intro⟩, step81214⟩, True.intro⟩, step81215⟩, True.intro⟩
  decide +kernel

theorem step81216 : Forces 13 101 10 [1,4,0,6,0,0,8,3,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step81217 : Forces 13 101 10 [1,4,9,6,0,0,8,3,0,7,0,2] [] Required := by
  refine priced 10000 [(714,p 0x3262d454a4a0524e4511ca40a51852882942),(1429,p 0x64c5a8a92940949c8962948)] ?_
  decide +kernel

theorem step141826 : Forces 13 101 11 [1,4,0,6,9,0,8,3,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step141827 : Forces 13 101 11 [1,4,10,6,9,0,8,3,0,7,0,2] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step141828 : Forces 13 101 11 [1,4,0,6,9,10,8,3,0,7,0,2] [] Required := by
  refine priced 21 [(1,p 0x64c5a8c98940a49c4a4c34618830c2),(1,p 0x64c5a8c98940949c4a4c2c518828c2)] ?_
  decide +kernel

theorem step141829 : Forces 13 101 11 [1,4,0,6,9,0,8,3,10,7,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831439882c518828c2),(1,p 0x64c5a862d2447314318824418820c2),(1,p 0x19316a1e318a1c318818c2)] ?_
  decide +kernel

theorem step383639 : Forces 13 101 14 [1,4,0,6,9,0,8,3,0,7,10,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step383640 : Forces 13 101 14 [1,4,13,6,9,0,8,3,0,7,10,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step421803 : Forces 13 101 15 [1,4,0,6,9,13,8,3,0,7,10,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step421804 : Forces 13 101 15 [1,4,14,6,9,13,8,3,0,7,10,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step421805 : Forces 13 101 15 [1,4,0,6,9,13,8,3,14,7,10,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step383641 : Forces 13 101 14 [1,4,0,6,9,13,8,3,0,7,10,2] [] Required := by
  refine splitGap ?_ step421803 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421804⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421805⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383642 : Forces 13 101 14 [1,4,0,6,9,0,8,3,13,7,10,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step312893 : Forces 13 101 13 [1,4,0,6,9,0,8,3,0,7,10,2] [] Required := by
  refine splitGap ?_ step383639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383640⟩, True.intro⟩, True.intro⟩, step383641⟩, True.intro⟩, True.intro⟩, step383642⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219709 : Forces 13 101 12 [1,4,0,6,9,0,8,3,0,7,10,2] [] Required := by
  refine advance 10 12 ?_ step312893
  decide +kernel

theorem step141830 : Forces 13 101 11 [1,4,0,6,9,0,8,3,0,7,10,2] [] Required := by
  refine advance 6 8 ?_ step219709
  decide +kernel

theorem step81218 : Forces 13 101 10 [1,4,0,6,9,0,8,3,0,7,0,2] [] Required := by
  refine splitGap ?_ step141826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141827⟩, True.intro⟩, True.intro⟩, step141828⟩, True.intro⟩, True.intro⟩, step141829⟩, True.intro⟩, step141830⟩, True.intro⟩
  decide +kernel

theorem step141831 : Forces 13 101 11 [1,4,0,6,0,9,8,3,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step141832 : Forces 13 101 11 [1,4,10,6,0,9,8,3,0,7,0,2] [] Required := by
  refine collision 1 4 5 8 20 ?_
  decide +kernel

theorem step141833 : Forces 13 101 11 [1,4,0,6,10,9,8,3,0,7,0,2] [] Required := by
  refine priced 10001 [(741,p 0x64c5a8c98940a49c4a4c34518828c2),(370,p 0x3262d454a4a04a4e2c418820c2),(2593,p 0x5ad6)] ?_
  decide +kernel

theorem step141834 : Forces 13 101 11 [1,4,0,6,0,9,8,3,10,7,0,2] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step141835 : Forces 13 101 11 [1,4,0,6,0,9,8,3,0,7,10,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step81219 : Forces 13 101 10 [1,4,0,6,0,9,8,3,0,7,0,2] [] Required := by
  refine splitGap ?_ step141831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141832⟩, True.intro⟩, step141833⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141834⟩, True.intro⟩, step141835⟩, True.intro⟩
  decide +kernel

theorem step81220 : Forces 13 101 10 [1,4,0,6,0,0,8,3,9,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step81221 : Forces 13 101 10 [1,4,0,6,0,0,8,3,0,7,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step38761 : Forces 13 101 9 [1,4,0,6,0,0,8,3,0,7,0,2] [] Required := by
  refine splitGap ?_ step81216 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81217⟩, True.intro⟩, step81218⟩, step81219⟩, True.intro⟩, True.intro⟩, step81220⟩, True.intro⟩, step81221⟩, True.intro⟩
  decide +kernel

theorem step38762 : Forces 13 101 9 [1,4,0,6,0,0,0,3,8,7,0,2] [] Required := by
  refine priced 10002 [(91,p 0x64c5a862d2316832aa641482c518828c2),(545,p 0x64c5a862d23168269a239482c518828c2),(91,p 0x64c5a862d23168269a239482c418820c2),(182,p 0x64c5a862d231682689e31482c418820c2),(182,p 0x64c5a862d231682689a31482c418820c2),(182,p 0x3262d431692689a314824418820c2)] ?_
  decide +kernel

theorem step81222 : Forces 13 101 10 [1,4,0,6,0,0,0,3,0,7,8,2] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step81223 : Forces 13 101 10 [1,4,9,6,0,0,0,3,0,7,8,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step81224 : Forces 13 101 10 [1,4,0,6,9,0,0,3,0,7,8,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step219710 : Forces 13 101 12 [1,4,0,6,0,9,0,3,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step219711 : Forces 13 101 12 [1,4,11,6,0,9,0,3,0,7,8,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step219712 : Forces 13 101 12 [1,4,0,6,11,9,0,3,0,7,8,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step312894 : Forces 13 101 13 [1,4,0,6,0,9,11,3,0,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step312895 : Forces 13 101 13 [1,4,12,6,0,9,11,3,0,7,8,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step383643 : Forces 13 101 14 [1,4,0,6,12,9,11,3,0,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step383644 : Forces 13 101 14 [1,4,13,6,12,9,11,3,0,7,8,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step383645 : Forces 13 101 14 [1,4,0,6,12,9,11,3,13,7,8,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step312896 : Forces 13 101 13 [1,4,0,6,12,9,11,3,0,7,8,2] [] Required := by
  refine splitGap ?_ step383643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383644⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383645⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312897 : Forces 13 101 13 [1,4,0,6,0,9,11,3,12,7,8,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step219713 : Forces 13 101 12 [1,4,0,6,0,9,11,3,0,7,8,2] [] Required := by
  refine splitGap ?_ step312894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312895⟩, True.intro⟩, step312896⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312897⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219714 : Forces 13 101 12 [1,4,0,6,0,9,0,3,11,7,8,2] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step141836 : Forces 13 101 11 [1,4,0,6,0,9,0,3,0,7,8,2] [] Required := by
  refine splitGap ?_ step219710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219711⟩, True.intro⟩, step219712⟩, True.intro⟩, step219713⟩, True.intro⟩, step219714⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81225 : Forces 13 101 10 [1,4,0,6,0,9,0,3,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step141836
  decide +kernel

theorem step219715 : Forces 13 101 12 [1,4,0,6,0,0,9,3,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step219716 : Forces 13 101 12 [1,4,11,6,0,0,9,3,0,7,8,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step219717 : Forces 13 101 12 [1,4,0,6,11,0,9,3,0,7,8,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step383646 : Forces 13 101 14 [1,4,0,6,0,11,9,3,0,7,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step383647 : Forces 13 101 14 [1,4,13,6,0,11,9,3,0,7,8,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step421806 : Forces 13 101 15 [1,4,0,6,13,11,9,3,0,7,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step421807 : Forces 13 101 15 [1,4,14,6,13,11,9,3,0,7,8,2] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step421808 : Forces 13 101 15 [1,4,0,6,13,11,9,3,14,7,8,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step383648 : Forces 13 101 14 [1,4,0,6,13,11,9,3,0,7,8,2] [] Required := by
  refine splitGap ?_ step421806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421807⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421808⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383649 : Forces 13 101 14 [1,4,0,6,0,11,9,3,13,7,8,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step312898 : Forces 13 101 13 [1,4,0,6,0,11,9,3,0,7,8,2] [] Required := by
  refine splitGap ?_ step383646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step383647⟩, True.intro⟩, step383648⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383649⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219718 : Forces 13 101 12 [1,4,0,6,0,11,9,3,0,7,8,2] [] Required := by
  refine advance 6 8 ?_ step312898
  decide +kernel

theorem step219719 : Forces 13 101 12 [1,4,0,6,0,0,9,3,11,7,8,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step141837 : Forces 13 101 11 [1,4,0,6,0,0,9,3,0,7,8,2] [] Required := by
  refine splitGap ?_ step219715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219716⟩, True.intro⟩, step219717⟩, step219718⟩, True.intro⟩, True.intro⟩, step219719⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step81226 : Forces 13 101 10 [1,4,0,6,0,0,9,3,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step141837
  decide +kernel

theorem step81227 : Forces 13 101 10 [1,4,0,6,0,0,0,3,9,7,8,2] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step38763 : Forces 13 101 9 [1,4,0,6,0,0,0,3,0,7,8,2] [] Required := by
  refine splitGap ?_ step81222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step81223⟩, True.intro⟩, step81224⟩, step81225⟩, step81226⟩, True.intro⟩, step81227⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17416 : Forces 13 101 8 [1,4,0,6,0,0,0,3,0,7,0,2] [] Required := by
  refine splitGap ?_ step38757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38758⟩, True.intro⟩, step38759⟩, step38760⟩, step38761⟩, True.intro⟩, step38762⟩, True.intro⟩, step38763⟩, True.intro⟩
  decide +kernel

end Pure13L101
