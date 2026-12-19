import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7883 : Forces 13 101 7 [1,0,0,4,0,0,3,0,5,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x1964c524c9283934472905962882),(1,p 0x1964c52499283913c62904922082),(1,p 0x64c528990838f34529038e1882)] ?_
  decide +kernel

theorem step7884 : Forces 13 101 7 [1,6,0,4,0,0,3,0,5,0,0,2] [] Required := by
  refine priced 10000 [(833,p 0xcb2629254a41c99e39482c518828c2),(417,p 0xcb2629254a41c99e394824418820c2),(2500,p 0x5ad6)] ?_
  decide +kernel

theorem step7885 : Forces 13 101 7 [1,0,6,4,0,0,3,0,5,0,0,2] [] Required := by
  refine priced 10003 [(152,p 0xcb2629264a41c99e39481ca3162882),(303,p 0xcb2629254941c99e314814a3162882),(606,p 0xcb2629254941c99e314814a3122082),(303,p 0xcb262924c941c89e314814a3122082),(151,p 0xcaa52924c941c796294814a3122082)] ?_
  decide +kernel

theorem step7886 : Forces 13 101 7 [1,0,0,4,6,0,3,0,5,0,0,2] [] Required := by
  refine priced 10000 [(370,p 0xcb2629264c41c99262893107962882),(371,p 0xcb2629254941c88e62873105962882),(370,p 0xcb2629254941c78e62873105922082),(185,p 0x65529490a1082),(741,p 0x316b0a1082)] ?_
  decide +kernel

theorem step7887 : Forces 13 101 7 [1,0,0,4,0,6,3,0,5,0,0,2] [] Required := by
  refine priced 9998 [(164,p 0xcb2629254941c4a0c44729079a3082),(984,p 0xcb2629254941c4a0c3c72904922082),(163,p 0xcb262924c941c4a0c3c72904922082),(164,p 0xcb262924c941c420c3c62904922082)] ?_
  decide +kernel

theorem step7888 : Forces 13 101 7 [1,0,0,4,0,0,3,6,5,0,0,2] [] Required := by
  refine priced 9999 [(223,p 0xcb26292314818a3994c929089e3882),(525,p 0xcb26292314818a3934472905962882),(39,p 0x32b94a4932c52904922082),(66,p 0x32b94a48f2c52904922082),(39,p 0xc94a50f2c52904922082),(840,p 0xc5ac38a1082)] ?_
  decide +kernel

theorem step7889 : Forces 13 101 7 [1,0,0,4,0,0,3,0,5,6,0,2] [] Required := by
  refine priced 10003 [(1429,p 0xc98b50c5a4a9483913c72905922082),(714,p 0x316b0a1082)] ?_
  decide +kernel

theorem step17079 : Forces 13 101 8 [1,0,0,4,0,0,3,0,5,0,6,2] [7] Required := by
  refine priced 18 [(1,p 0x64c524c9283934472905962882),(1,p 0x64c52499283913c62904922082),(1,p 0xc528990838f34529038e1882)] ?_
  decide +kernel

theorem step17080 : Forces 13 101 8 [1,7,0,4,0,0,3,0,5,0,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step17081 : Forces 13 101 8 [1,0,7,4,0,0,3,0,5,0,6,2] [] Required := by
  refine priced 10003 [(97,p 0x32629264c41c9a239481ca3162882),(111,p 0x32629254941c9a239481ca3162882),(209,p 0x32629254941c99e39481ca3162882),(416,p 0x32629254941c99e314814a3122082),(209,p 0x3262924c941c89e314814a3122082),(486,p 0x325a924c941c896294814a3122082)] ?_
  decide +kernel

theorem step17082 : Forces 13 101 8 [1,0,0,4,7,0,3,0,5,0,6,2] [] Required := by
  refine priced 10000 [(186,p 0x32629264c41ca9262893107962882),(373,p 0x32629264941c99062873105962882),(124,p 0x32629254941c88e62873105962882),(373,p 0x32629254941c78e62873105922082),(124,p 0x3262924c941c78e62873105922082),(777,p 0xa1082)] ?_
  decide +kernel

theorem step17083 : Forces 13 101 8 [1,0,0,4,0,7,3,0,5,0,6,2] [] Required := by
  refine priced 10002 [(294,p 0x32629254941c4a0c3c72906962882),(882,p 0x32629254941c4a0c3c72904922082),(295,p 0x3262924c941c4a0c3c72904922082)] ?_
  decide +kernel

theorem step17084 : Forces 13 101 8 [1,0,0,4,0,0,3,7,5,0,6,2] [] Required := by
  refine priced 9996 [(261,p 0x326292314818a3994c929089e3882),(66,p 0x326292314818a3934472905962882),(392,p 0x326292314818a3933c72905962882),(65,p 0x19314918a4133c72905962882),(1111,p 0x38a1082)] ?_
  decide +kernel

theorem step17085 : Forces 13 101 8 [1,0,0,4,0,0,3,0,5,7,6,2] [] Required := by
  refine priced 10002 [(714,p 0xb9483913c72905922082),(357,p 0xa9483913c72905922082),(358,p 0x992838f3c62904922082),(357,p 0x10840f2c529038a1082)] ?_
  decide +kernel

theorem step7890 : Forces 13 101 7 [1,0,0,4,0,0,3,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step17079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step17080⟩, step17081⟩, True.intro⟩, step17082⟩, step17083⟩, True.intro⟩, step17084⟩, True.intro⟩, step17085⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3068 : Forces 13 101 6 [1,0,0,4,0,0,3,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step7883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step7884⟩, step7885⟩, True.intro⟩, step7886⟩, step7887⟩, True.intro⟩, step7888⟩, True.intro⟩, step7889⟩, step7890⟩, True.intro⟩
  decide +kernel

theorem step7891 : Forces 13 101 7 [1,0,0,4,0,0,3,0,0,5,0,2] [6] Required := by
  refine priced 18 [(1,p 0x19316a32c9283934472905962882),(1,p 0x19316a3299283913c62904922082),(1,p 0x19316a26990838f34529038e1882)] ?_
  decide +kernel

theorem step38101 : Forces 13 101 9 [1,6,0,4,0,0,3,0,0,5,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c9a239482c518828c2),(1,p 0xc98b5194c941c89e314824418820c2),(1,p 0xc98b5134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step38102 : Forces 13 101 9 [1,6,8,4,0,0,3,0,0,5,0,2] [] Required := by
  refine priced 10 [(1,p 0x19316a3299283913c52902946),(1,p 0x19316a2a99283913c52902946)] ?_
  decide +kernel

theorem step38103 : Forces 13 101 9 [1,6,0,4,8,0,3,0,0,5,0,2] [] Required := by
  refine priced 16 [(1,p 0x64c5a8caa520e44831441882c518828c2),(1,p 0x64c5a8caa520e44731439882c418820c2)] ?_
  decide +kernel

theorem step79971 : Forces 13 101 10 [1,6,0,4,0,8,3,0,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step79972 : Forces 13 101 10 [1,6,9,4,0,8,3,0,0,5,0,2] [] Required := by
  refine priced 10 [(1,p 0x64c5a8ca64a0e21061e3148),(1,p 0x64c5a8aa64a0e21061e3148)] ?_
  decide +kernel

theorem step79973 : Forces 13 101 10 [1,6,0,4,9,8,3,0,0,5,0,2] [] Required := by
  refine priced 40 [(2,p 0x3262d4659310714830941442083c718838c2),(3,p 0x64c5a8aa2420e1c318818c2),(1,p 0xc98b51544841c18c6),(2,p 0xc5ac4a52)] ?_
  decide +kernel

theorem step140552 : Forces 13 101 11 [1,6,0,4,0,8,3,9,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step140553 : Forces 13 101 11 [1,6,10,4,0,8,3,9,0,5,0,2] [] Required := by
  refine collision 1 4 5 8 20 ?_
  decide +kernel

theorem step140554 : Forces 13 101 11 [1,6,0,4,10,8,3,9,0,5,0,2] [] Required := by
  refine priced 10005 [(667,p 0xc98b519312818938a4984a4a3c718838c2),(1666,p 0x62d6)] ?_
  decide +kernel

theorem step140555 : Forces 13 101 11 [1,6,0,4,0,8,3,9,10,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step140556 : Forces 13 101 11 [1,6,0,4,0,8,3,9,0,5,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step79974 : Forces 13 101 10 [1,6,0,4,0,8,3,9,0,5,0,2] [] Required := by
  refine splitGap ?_ step140552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140553⟩, True.intro⟩, step140554⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140555⟩, True.intro⟩, step140556⟩, True.intro⟩
  decide +kernel

theorem step79975 : Forces 13 101 10 [1,6,0,4,0,8,3,0,9,5,0,2] [] Required := by
  refine priced 10003 [(556,p 0x3262d431692a520e25061e394824418820c2),(1111,p 0x3262d43169264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step79976 : Forces 13 101 10 [1,6,0,4,0,8,3,0,0,5,9,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step38104 : Forces 13 101 9 [1,6,0,4,0,8,3,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step79971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79972⟩, True.intro⟩, step79973⟩, True.intro⟩, True.intro⟩, step79974⟩, step79975⟩, True.intro⟩, step79976⟩, True.intro⟩
  decide +kernel

theorem step79977 : Forces 13 101 10 [1,6,0,4,0,0,3,8,0,5,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step79978 : Forces 13 101 10 [1,6,9,4,0,0,3,8,0,5,0,2] [] Required := by
  refine priced 10000 [(161,p 0x3262d464a4a0524e4d11ca40a51852882942),(323,p 0x3262d464a4a0524e44f14a40a51852882942),(806,p 0x64c5a8a94940949c89e2948),(968,p 0x3262d44c94a079a2948)] ?_
  decide +kernel

theorem step79979 : Forces 13 101 10 [1,6,0,4,9,0,3,8,0,5,0,2] [] Required := by
  refine priced 10000 [(139,p 0x3262d464c4a0624e4c831441882c518828c2),(139,p 0x3262d464c4a05a4e44831441882c518828c2),(694,p 0x3262d464a4a0524e44831441882c518828c2),(139,p 0x3262d464a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step140557 : Forces 13 101 11 [1,6,0,4,0,9,3,8,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step140558 : Forces 13 101 11 [1,6,10,4,0,9,3,8,0,5,0,2] [] Required := by
  refine collision 1 4 5 8 20 ?_
  decide +kernel

theorem step140559 : Forces 13 101 11 [1,6,0,4,10,9,3,8,0,5,0,2] [] Required := by
  refine priced 10005 [(667,p 0xc98b519312818938a4984a4a3c718838c2),(1666,p 0x62d6)] ?_
  decide +kernel

theorem step140560 : Forces 13 101 11 [1,6,0,4,0,9,3,8,10,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step140561 : Forces 13 101 11 [1,6,0,4,0,9,3,8,0,5,10,2] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step79980 : Forces 13 101 10 [1,6,0,4,0,9,3,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step140557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140558⟩, True.intro⟩, step140559⟩, True.intro⟩, True.intro⟩, True.intro⟩, step140560⟩, True.intro⟩, step140561⟩, True.intro⟩
  decide +kernel

theorem step79981 : Forces 13 101 10 [1,6,0,4,0,0,3,8,9,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step79982 : Forces 13 101 10 [1,6,0,4,0,0,3,8,0,5,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step38105 : Forces 13 101 9 [1,6,0,4,0,0,3,8,0,5,0,2] [] Required := by
  refine splitGap ?_ step79977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79978⟩, True.intro⟩, step79979⟩, step79980⟩, True.intro⟩, True.intro⟩, step79981⟩, True.intro⟩, step79982⟩, True.intro⟩
  decide +kernel

theorem step38106 : Forces 13 101 9 [1,6,0,4,0,0,3,0,8,5,0,2] [] Required := by
  refine priced 7 [(1,p 0x64c5a862d254a41c89e39482c418820c2)] ?_
  decide +kernel

theorem step79983 : Forces 13 101 10 [1,6,0,4,0,0,3,0,0,5,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step79984 : Forces 13 101 10 [1,6,9,4,0,0,3,0,0,5,8,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step79985 : Forces 13 101 10 [1,6,0,4,9,0,3,0,0,5,8,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step218234 : Forces 13 101 12 [1,6,0,4,0,9,3,0,0,5,8,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step218235 : Forces 13 101 12 [1,6,11,4,0,9,3,0,0,5,8,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step218236 : Forces 13 101 12 [1,6,0,4,11,9,3,0,0,5,8,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step447408 : Forces 13 101 17 [1,6,0,4,0,9,3,11,0,5,8,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step447409 : Forces 13 101 17 [1,6,16,4,0,9,3,11,0,5,8,2] [] Required := by
  refine collision 0 3 5 8 23 ?_
  decide +kernel

theorem step450043 : Forces 13 101 18 [1,6,0,4,16,9,3,11,0,5,8,2] [17] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step450044 : Forces 13 101 18 [1,6,17,4,16,9,3,11,0,5,8,2] [] Required := by
  refine collision 1 3 5 8 23 ?_
  decide +kernel

theorem step450045 : Forces 13 101 18 [1,6,0,4,16,9,3,11,17,5,8,2] [] Required := by
  refine collision 3 7 8 12 32 ?_
  decide +kernel

theorem step447410 : Forces 13 101 17 [1,6,0,4,16,9,3,11,0,5,8,2] [] Required := by
  refine splitGap ?_ step450043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450044⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450045⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step450046 : Forces 13 101 18 [1,6,0,4,0,9,3,11,16,5,8,2] [17] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step450047 : Forces 13 101 18 [1,6,17,4,0,9,3,11,16,5,8,2] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step450048 : Forces 13 101 18 [1,6,0,4,17,9,3,11,16,5,8,2] [] Required := by
  refine collision 4 7 8 11 29 ?_
  decide +kernel

theorem step447411 : Forces 13 101 17 [1,6,0,4,0,9,3,11,16,5,8,2] [] Required := by
  refine splitGap ?_ step450046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450047⟩, True.intro⟩, step450048⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step439847 : Forces 13 101 16 [1,6,0,4,0,9,3,11,0,5,8,2] [] Required := by
  refine splitGap ?_ step447408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step447409⟩, True.intro⟩, step447410⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447411⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step421378 : Forces 13 101 15 [1,6,0,4,0,9,3,11,0,5,8,2] [] Required := by
  refine advance 9 12 ?_ step439847
  decide +kernel

theorem step382723 : Forces 13 101 14 [1,6,0,4,0,9,3,11,0,5,8,2] [] Required := by
  refine advance 6 8 ?_ step421378
  decide +kernel

theorem step311407 : Forces 13 101 13 [1,6,0,4,0,9,3,11,0,5,8,2] [] Required := by
  refine advance 9 11 ?_ step382723
  decide +kernel

theorem step218237 : Forces 13 101 12 [1,6,0,4,0,9,3,11,0,5,8,2] [] Required := by
  refine advance 5 7 ?_ step311407
  decide +kernel

theorem step218238 : Forces 13 101 12 [1,6,0,4,0,9,3,0,11,5,8,2] [] Required := by
  refine priced 10003 [(556,p 0x2a520e25061e394824418820c2),(1111,p 0x264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step140562 : Forces 13 101 11 [1,6,0,4,0,9,3,0,0,5,8,2] [] Required := by
  refine splitGap ?_ step218234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218235⟩, True.intro⟩, step218236⟩, True.intro⟩, True.intro⟩, step218237⟩, step218238⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79986 : Forces 13 101 10 [1,6,0,4,0,9,3,0,0,5,8,2] [] Required := by
  refine advance 10 12 ?_ step140562
  decide +kernel

theorem step218239 : Forces 13 101 12 [1,6,0,4,0,0,3,9,0,5,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step218240 : Forces 13 101 12 [1,6,11,4,0,0,3,9,0,5,8,2] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step218241 : Forces 13 101 12 [1,6,0,4,11,0,3,9,0,5,8,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step447412 : Forces 13 101 17 [1,6,0,4,0,11,3,9,0,5,8,2] [16] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step447413 : Forces 13 101 17 [1,6,16,4,0,11,3,9,0,5,8,2] [] Required := by
  refine collision 0 3 5 8 23 ?_
  decide +kernel

theorem step450049 : Forces 13 101 18 [1,6,0,4,16,11,3,9,0,5,8,2] [17] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step450050 : Forces 13 101 18 [1,6,17,4,16,11,3,9,0,5,8,2] [] Required := by
  refine collision 1 3 5 8 23 ?_
  decide +kernel

theorem step450051 : Forces 13 101 18 [1,6,0,4,16,11,3,9,17,5,8,2] [] Required := by
  refine collision 4 7 8 11 30 ?_
  decide +kernel

theorem step447414 : Forces 13 101 17 [1,6,0,4,16,11,3,9,0,5,8,2] [] Required := by
  refine splitGap ?_ step450049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450050⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450051⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step447415 : Forces 13 101 17 [1,6,0,4,0,11,3,9,16,5,8,2] [] Required := by
  refine priced 11 [(1,p 0x2241482c518828c2)] ?_
  decide +kernel

theorem step439848 : Forces 13 101 16 [1,6,0,4,0,11,3,9,0,5,8,2] [] Required := by
  refine splitGap ?_ step447412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step447413⟩, True.intro⟩, step447414⟩, True.intro⟩, True.intro⟩, True.intro⟩, step447415⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step421379 : Forces 13 101 15 [1,6,0,4,0,11,3,9,0,5,8,2] [] Required := by
  refine advance 9 12 ?_ step439848
  decide +kernel

theorem step382724 : Forces 13 101 14 [1,6,0,4,0,11,3,9,0,5,8,2] [] Required := by
  refine advance 5 7 ?_ step421379
  decide +kernel

theorem step311408 : Forces 13 101 13 [1,6,0,4,0,11,3,9,0,5,8,2] [] Required := by
  refine advance 9 11 ?_ step382724
  decide +kernel

theorem step218242 : Forces 13 101 12 [1,6,0,4,0,11,3,9,0,5,8,2] [] Required := by
  refine advance 6 8 ?_ step311408
  decide +kernel

theorem step218243 : Forces 13 101 12 [1,6,0,4,0,0,3,9,11,5,8,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step140563 : Forces 13 101 11 [1,6,0,4,0,0,3,9,0,5,8,2] [] Required := by
  refine splitGap ?_ step218239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218240⟩, True.intro⟩, step218241⟩, step218242⟩, True.intro⟩, True.intro⟩, step218243⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79987 : Forces 13 101 10 [1,6,0,4,0,0,3,9,0,5,8,2] [] Required := by
  refine advance 10 12 ?_ step140563
  decide +kernel

theorem step79988 : Forces 13 101 10 [1,6,0,4,0,0,3,0,9,5,8,2] [] Required := by
  refine priced 9997 [(370,p 0x54a41c89e39482c518828c2),(741,p 0x54a41c89e394824418820c2),(370,p 0x54a41c79e394824418820c2)] ?_
  decide +kernel

theorem step38107 : Forces 13 101 9 [1,6,0,4,0,0,3,0,0,5,8,2] [] Required := by
  refine splitGap ?_ step79983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79984⟩, True.intro⟩, step79985⟩, step79986⟩, True.intro⟩, step79987⟩, step79988⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17086 : Forces 13 101 8 [1,6,0,4,0,0,3,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step38101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38102⟩, True.intro⟩, step38103⟩, step38104⟩, True.intro⟩, step38105⟩, step38106⟩, True.intro⟩, step38107⟩, True.intro⟩
  decide +kernel

theorem step7892 : Forces 13 101 7 [1,6,0,4,0,0,3,0,0,5,0,2] [] Required := by
  refine advance 0 2 ?_ step17086
  decide +kernel

theorem step7893 : Forces 13 101 7 [1,0,6,4,0,0,3,0,0,5,0,2] [] Required := by
  refine priced 4999 [(104,p 0xc98b51964c41caa2414820a31e3882),(417,p 0xc98b51954941c89e314814a3122082),(208,p 0xc98b5154c841c896294814a3122082)] ?_
  decide +kernel

theorem step7894 : Forces 13 101 7 [1,0,0,4,6,0,3,0,0,5,0,2] [] Required := by
  refine priced 10002 [(134,p 0xc98b51964b41c89062883106962882),(150,p 0xc98b51964b41c89062883105962882),(134,p 0xc98b51954a41c89062873105962882),(492,p 0xc98b51954a41c88e62873105962882),(135,p 0xc98b51954941c88e62873105962882),(462,p 0x64c5a8aa2420e3c731438a1082),(344,p 0x325ad421080a1082)] ?_
  decide +kernel

theorem step17087 : Forces 13 101 8 [1,0,0,4,0,6,3,0,0,5,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51964941c4a0c4472905962882),(1,p 0xc98b5194c941c420c3c62904922082),(1,p 0x64c5a89a6420e34529038e1882)] ?_
  decide +kernel

theorem step140564 : Forces 13 101 11 [1,7,0,4,0,6,3,0,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step140565 : Forces 13 101 11 [1,7,10,4,0,6,3,0,0,5,0,2] [] Required := by
  refine priced 10000 [(278,p 0xc98b51954a41c4a0c4472903146),(278,p 0x64c5a8caa520e25061e3148),(555,p 0x64c5a8ca64a0e21061e3148),(833,p 0x64c5a8aa2420e21061e2948)] ?_
  decide +kernel

theorem step140566 : Forces 13 101 11 [1,7,0,4,10,6,3,0,0,5,0,2] [] Required := by
  refine priced 21 [(1,p 0x3262d4659310714830941442083c718838c2),(1,p 0xc98b5194c941c420c24418820c2)] ?_
  decide +kernel

theorem step140567 : Forces 13 101 11 [1,7,0,4,0,6,3,10,0,5,0,2] [] Required := by
  refine priced 10001 [(526,p 0x3262d464a4a0524e25262239482c418820c2),(527,p 0x19316a32525025271e394824418820c2),(526,p 0xc98b51525281e314824418820c2)] ?_
  decide +kernel

theorem step140568 : Forces 13 101 11 [1,7,0,4,0,6,3,0,10,5,0,2] [] Required := by
  refine priced 25 [(1,p 0x3262d431692a4a0e25061e39482c418820c2),(2,p 0x3262d431692a4a0e25061e394824418820c2),(1,p 0x3262d4316926420e21061e394824418820c2)] ?_
  decide +kernel

theorem step218244 : Forces 13 101 12 [1,7,0,4,0,6,3,0,0,5,10,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step218245 : Forces 13 101 12 [1,7,11,4,0,6,3,0,0,5,10,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step218246 : Forces 13 101 12 [1,7,0,4,11,6,3,0,0,5,10,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step382725 : Forces 13 101 14 [1,7,0,4,0,6,3,11,0,5,10,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step382726 : Forces 13 101 14 [1,7,13,4,0,6,3,11,0,5,10,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step382727 : Forces 13 101 14 [1,7,0,4,13,6,3,11,0,5,10,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step382728 : Forces 13 101 14 [1,7,0,4,0,6,3,11,13,5,10,2] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step311409 : Forces 13 101 13 [1,7,0,4,0,6,3,11,0,5,10,2] [] Required := by
  refine splitGap ?_ step382725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382726⟩, True.intro⟩, step382727⟩, True.intro⟩, True.intro⟩, True.intro⟩, step382728⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218247 : Forces 13 101 12 [1,7,0,4,0,6,3,11,0,5,10,2] [] Required := by
  refine advance 10 12 ?_ step311409
  decide +kernel

theorem step218248 : Forces 13 101 12 [1,7,0,4,0,6,3,0,11,5,10,2] [] Required := by
  refine priced 10003 [(556,p 0x2a520e25061e394824418820c2),(1111,p 0x264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step140569 : Forces 13 101 11 [1,7,0,4,0,6,3,0,0,5,10,2] [] Required := by
  refine splitGap ?_ step218244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218245⟩, True.intro⟩, step218246⟩, True.intro⟩, True.intro⟩, step218247⟩, step218248⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79989 : Forces 13 101 10 [1,7,0,4,0,6,3,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step140564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140565⟩, True.intro⟩, step140566⟩, True.intro⟩, True.intro⟩, step140567⟩, step140568⟩, True.intro⟩, step140569⟩, True.intro⟩
  decide +kernel

theorem step38108 : Forces 13 101 9 [1,7,0,4,0,6,3,0,0,5,0,2] [] Required := by
  refine advance 5 7 ?_ step79989
  decide +kernel

theorem step17088 : Forces 13 101 8 [1,7,0,4,0,6,3,0,0,5,0,2] [] Required := by
  refine advance 0 2 ?_ step38108
  decide +kernel

theorem step17089 : Forces 13 101 8 [1,0,7,4,0,6,3,0,0,5,0,2] [] Required := by
  refine priced 100 [(10,p 0x64c5a8caa520e25061e394818a3122082),(3,p 0x64c5a8aa2420e21061e314814a3122082),(2,p 0xc98b51544841c420c14a5122082),(5,p 0x3262d421080a1082)] ?_
  decide +kernel

theorem step17090 : Forces 13 101 8 [1,0,0,4,7,6,3,0,0,5,0,2] [] Required := by
  refine priced 9999 [(86,p 0x64c5a8cb2620e31061882894108a24082),(29,p 0x64c5a8cb2620e31061282894108a24082),(86,p 0x3262d4659310718830941479e3882),(891,p 0x19316a3299283884184922082),(431,p 0xc98b5134c841c38e1882)] ?_
  decide +kernel

theorem step17091 : Forces 13 101 8 [1,0,0,4,0,6,3,7,0,5,0,2] [] Required := by
  refine priced 10002 [(450,p 0x64c5a8c98940c49c5a4c44829079a3082),(181,p 0x64c5a8c98940a49c524c4482906922082),(360,p 0x19316a2a4a503462904922082),(541,p 0x64c5a838a1082)] ?_
  decide +kernel

theorem step17092 : Forces 13 101 8 [1,0,0,4,0,6,3,0,7,5,0,2] [] Required := by
  refine priced 10002 [(463,p 0x64c5a862d254a41c4a0c4472905922082),(93,p 0x64c5a862d24c941c420c3c72904922082),(1018,p 0x64c5a862d24c941c420c3c62904922082),(93,p 0x3262d4316926420e3c629038a1082)] ?_
  decide +kernel

theorem step17093 : Forces 13 101 8 [1,0,0,4,0,6,3,0,0,5,7,2] [] Required := by
  refine collision 5 7 10 12 9 ?_
  decide +kernel

theorem step7895 : Forces 13 101 7 [1,0,0,4,0,6,3,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step17087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step17088⟩, step17089⟩, True.intro⟩, step17090⟩, True.intro⟩, True.intro⟩, step17091⟩, step17092⟩, True.intro⟩, step17093⟩, True.intro⟩
  decide +kernel

theorem step17094 : Forces 13 101 8 [1,0,0,4,0,0,3,6,0,5,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51931281293934472905962882),(1,p 0xc98b51925281293913c62904922082),(1,p 0x64c5a8992940f34529038e1882)] ?_
  decide +kernel

theorem step140570 : Forces 13 101 11 [1,7,0,4,0,0,3,6,0,5,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step140571 : Forces 13 101 11 [1,7,10,4,0,0,3,6,0,5,0,2] [] Required := by
  refine priced 10002 [(556,p 0x3262d464a4a0524e4d11ca40a51852882942),(833,p 0x64c5a8a92940949c89a2948),(833,p 0x3262d44c94a07962948)] ?_
  decide +kernel

theorem step140572 : Forces 13 101 11 [1,7,0,4,10,0,3,6,0,5,0,2] [] Required := by
  refine priced 10001 [(159,p 0x3262d464c4a0624e54931441882c518828c2),(952,p 0x3262d464a4a0524e44831439882c518828c2),(476,p 0xb5ac318c)] ?_
  decide +kernel

theorem step140573 : Forces 13 101 11 [1,7,0,4,0,10,3,6,0,5,0,2] [] Required := by
  refine priced 10002 [(635,p 0x3262d464c4a0624e29262241483c518828c2),(159,p 0x19316a2a525025271e39482c418820c2),(317,p 0x3262d4252916294824418820c2)] ?_
  decide +kernel

theorem step140574 : Forces 13 101 11 [1,7,0,4,0,0,3,6,10,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step218249 : Forces 13 101 12 [1,7,0,4,0,0,3,6,0,5,10,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step218250 : Forces 13 101 12 [1,7,11,4,0,0,3,6,0,5,10,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step218251 : Forces 13 101 12 [1,7,0,4,11,0,3,6,0,5,10,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step218252 : Forces 13 101 12 [1,7,0,4,0,11,3,6,0,5,10,2] [] Required := by
  refine priced 10004 [(667,p 0x64c4a0624e29262241483c518828c2),(666,p 0x252916294824318818c2)] ?_
  decide +kernel

theorem step218253 : Forces 13 101 12 [1,7,0,4,0,0,3,6,11,5,10,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step140575 : Forces 13 101 11 [1,7,0,4,0,0,3,6,0,5,10,2] [] Required := by
  refine splitGap ?_ step218249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218250⟩, True.intro⟩, step218251⟩, step218252⟩, True.intro⟩, True.intro⟩, step218253⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79990 : Forces 13 101 10 [1,7,0,4,0,0,3,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step140570 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140571⟩, True.intro⟩, step140572⟩, step140573⟩, True.intro⟩, True.intro⟩, step140574⟩, True.intro⟩, step140575⟩, True.intro⟩
  decide +kernel

theorem step38109 : Forces 13 101 9 [1,7,0,4,0,0,3,6,0,5,0,2] [] Required := by
  refine advance 6 8 ?_ step79990
  decide +kernel

theorem step17095 : Forces 13 101 8 [1,7,0,4,0,0,3,6,0,5,0,2] [] Required := by
  refine advance 0 2 ?_ step38109
  decide +kernel

theorem step17096 : Forces 13 101 8 [1,0,7,4,0,0,3,6,0,5,0,2] [] Required := by
  refine priced 10002 [(189,p 0x64c5a8c98940c49cca241481ca3162882),(283,p 0x64c5a8c98940c49c8a239481ca3162882),(94,p 0x64c5a8c94940a49c89a294814a3122082),(943,p 0x3262d45494a089a294814a3122082),(189,p 0x64b5a8318c)] ?_
  decide +kernel

theorem step17097 : Forces 13 101 8 [1,0,0,4,7,0,3,6,0,5,0,2] [] Required := by
  refine priced 50 [(2,p 0x64c5a8c98940c49c99062883106962882),(1,p 0x64c5a8c94940a49c89062883106962882),(2,p 0x64c5a8c94940a49c89062883105962882),(1,p 0x64c5a848a1082),(4,p 0x316b0a1082)] ?_
  decide +kernel

theorem step17098 : Forces 13 101 8 [1,0,0,4,0,7,3,6,0,5,0,2] [] Required := by
  refine priced 10002 [(450,p 0x64c5a8c98940c49c5a4c44829079a3082),(181,p 0x64c5a8c98940a49c524c4482906922082),(360,p 0x19316a2a4a503462904922082),(541,p 0x64c5a838a1082)] ?_
  decide +kernel

theorem step17099 : Forces 13 101 8 [1,0,0,4,0,0,3,6,7,5,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b4134472905962882),(1,p 0x19316a18b4913c62904922082),(1,p 0xc98b50f34529038e1882)] ?_
  decide +kernel

theorem step17100 : Forces 13 101 8 [1,0,0,4,0,0,3,6,0,5,7,2] [] Required := by
  refine collision 6 8 10 12 9 ?_
  decide +kernel

theorem step7896 : Forces 13 101 7 [1,0,0,4,0,0,3,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step17094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step17095⟩, step17096⟩, True.intro⟩, step17097⟩, step17098⟩, True.intro⟩, True.intro⟩, step17099⟩, True.intro⟩, step17100⟩, True.intro⟩
  decide +kernel

theorem step7897 : Forces 13 101 7 [1,0,0,4,0,0,3,0,6,5,0,2] [] Required := by
  refine priced 10003 [(1429,p 0xc98b50c5a4a9483913c72905922082),(714,p 0x316b0a1082)] ?_
  decide +kernel

theorem step17101 : Forces 13 101 8 [1,0,0,4,0,0,3,0,0,5,6,2] [7] Required := by
  refine priced 18 [(1,p 0x32c9283934472905962882),(1,p 0x3299283913c62904922082),(1,p 0x26990838f34529038e1882)] ?_
  decide +kernel

theorem step17102 : Forces 13 101 8 [1,7,0,4,0,0,3,0,0,5,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step17103 : Forces 13 101 8 [1,0,7,4,0,0,3,0,0,5,6,2] [] Required := by
  refine collision 2 4 9 11 11 ?_
  decide +kernel

theorem step17104 : Forces 13 101 8 [1,0,0,4,7,0,3,0,0,5,6,2] [] Required := by
  refine collision 3 5 9 11 11 ?_
  decide +kernel

theorem step17105 : Forces 13 101 8 [1,0,0,4,0,7,3,0,0,5,6,2] [] Required := by
  refine priced 10001 [(106,p 0x1964c41c520c4482907962882),(1171,p 0x1954941c420c3c72905922082),(106,p 0x9a2420e2c529048a1082),(213,p 0x26890838529448a1082),(744,p 0x21080a1082)] ?_
  decide +kernel

theorem step17106 : Forces 13 101 8 [1,0,0,4,0,0,3,7,0,5,6,2] [] Required := by
  refine priced 9998 [(714,p 0x1931281893934482905962882),(715,p 0x12948f2c529048a1082),(714,p 0x34529448a1082),(714,p 0x631838a1082)] ?_
  decide +kernel

theorem step17107 : Forces 13 101 8 [1,0,0,4,0,0,3,0,7,5,6,2] [] Required := by
  refine priced 10002 [(714,p 0xb9483913c72905922082),(357,p 0xa9483913c72905922082),(358,p 0x992838f3c62904922082),(357,p 0x10840f2c529038a1082)] ?_
  decide +kernel

theorem step7898 : Forces 13 101 7 [1,0,0,4,0,0,3,0,0,5,6,2] [] Required := by
  refine splitGap ?_ step17101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step17102⟩, step17103⟩, True.intro⟩, step17104⟩, step17105⟩, True.intro⟩, step17106⟩, step17107⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3069 : Forces 13 101 6 [1,0,0,4,0,0,3,0,0,5,0,2] [] Required := by
  refine splitGap ?_ step7891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step7892⟩, step7893⟩, True.intro⟩, step7894⟩, step7895⟩, True.intro⟩, step7896⟩, step7897⟩, True.intro⟩, step7898⟩, True.intro⟩
  decide +kernel

end Pure13L101
