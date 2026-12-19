import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step46507 : Forces 13 101 9 [3,1,0,7,0,6,5,0,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e25062239482c518828c2),(1,p 0xcb2ca64a0e21061e314824418820c2),(1,p 0x6594d321071a29481c318818c2)] ?_
  decide +kernel

theorem step46508 : Forces 13 101 9 [3,1,8,7,0,6,5,0,0,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x196594c941c420c3c52902946),(1,p 0x196554c941c420c3c52902946)] ?_
  decide +kernel

theorem step46509 : Forces 13 101 9 [3,1,0,7,8,6,5,0,0,0,0,2] [] Required := by
  refine priced 33 [(1,p 0x659659290714830941442083c718838c2),(3,p 0x196594c941c420c24418820c2),(2,p 0xcaa9a2420e)] ?_
  decide +kernel

theorem step46510 : Forces 13 101 9 [3,1,0,7,0,6,5,8,0,0,0,2] [] Required := by
  refine priced 10002 [(833,p 0x65964a4a04a4e252622394824418820c2),(834,p 0x32caa4a5025271e314824418820c2),(833,p 0x325294)] ?_
  decide +kernel

theorem step46511 : Forces 13 101 9 [3,1,0,7,0,6,5,0,8,0,0,2] [] Required := by
  refine priced 9998 [(90,p 0x659314932620e29062649483c718838c2),(541,p 0x65931492a4a0e25061e39482c518820c2),(360,p 0x65931492a4a0e25061e394824418820c2),(360,p 0x65931492a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step95405 : Forces 13 101 10 [3,1,0,7,0,6,5,0,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step95406 : Forces 13 101 10 [3,1,9,7,0,6,5,0,0,8,0,2] [] Required := by
  refine priced 10 [(1,p 0xc98b5194c941c420c3c52902946),(1,p 0xc98b5154c941c420c3c52902946)] ?_
  decide +kernel

theorem step95407 : Forces 13 101 10 [3,1,0,7,9,6,5,0,0,8,0,2] [] Required := by
  refine priced 10002 [(357,p 0x19316a32a928388418420a2c518820c2),(714,p 0x19316a32a928388418420a24418820c2),(358,p 0xc98b5194c841c420c24418818c2),(357,p 0xc98b51544841c420c1c318818c2)] ?_
  decide +kernel

theorem step159938 : Forces 13 101 11 [3,1,0,7,0,6,5,9,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step159939 : Forces 13 101 11 [3,1,10,7,0,6,5,9,0,8,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step159940 : Forces 13 101 11 [3,1,0,7,10,6,5,9,0,8,0,2] [] Required := by
  refine priced 10004 [(222,p 0x19316a326250312718930a4944a4844818838c2),(445,p 0xc98b519312814938a4984a4a3c718830c2)] ?_
  decide +kernel

theorem step159941 : Forces 13 101 11 [3,1,0,7,0,6,5,9,10,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step159942 : Forces 13 101 11 [3,1,0,7,0,6,5,9,0,8,10,2] [] Required := by
  refine collision 5 8 9 12 20 ?_
  decide +kernel

theorem step95408 : Forces 13 101 10 [3,1,0,7,0,6,5,9,0,8,0,2] [] Required := by
  refine splitGap ?_ step159938 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159939⟩, True.intro⟩, step159940⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159941⟩, True.intro⟩, step159942⟩, True.intro⟩
  decide +kernel

theorem step95409 : Forces 13 101 10 [3,1,0,7,0,6,5,0,9,8,0,2] [] Required := by
  refine priced 10005 [(152,p 0x3262d4316932620e2d062a49483c718838c2),(227,p 0x3262d431692a520e25061e394824418820c2),(1060,p 0x3262d43169264a0e21061e314824418820c2),(303,p 0xc5ac294a)] ?_
  decide +kernel

theorem step95410 : Forces 13 101 10 [3,1,0,7,0,6,5,0,0,8,9,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step46512 : Forces 13 101 9 [3,1,0,7,0,6,5,0,0,8,0,2] [] Required := by
  refine splitGap ?_ step95405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95406⟩, True.intro⟩, step95407⟩, True.intro⟩, True.intro⟩, step95408⟩, step95409⟩, True.intro⟩, step95410⟩, True.intro⟩
  decide +kernel

theorem step95411 : Forces 13 101 10 [3,1,0,7,0,6,5,0,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step95412 : Forces 13 101 10 [3,1,9,7,0,6,5,0,0,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step95413 : Forces 13 101 10 [3,1,0,7,9,6,5,0,0,0,8,2] [] Required := by
  refine priced 10001 [(417,p 0x1965931071483094144a083c718838c2),(416,p 0xcb2a928388418420a2c518828c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step340222 : Forces 13 101 13 [3,1,0,7,0,6,5,9,0,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step340223 : Forces 13 101 13 [3,1,12,7,0,6,5,9,0,0,8,2] [] Required := by
  refine collision 1 4 5 8 20 ?_
  decide +kernel

theorem step340224 : Forces 13 101 13 [3,1,0,7,12,6,5,9,0,0,8,2] [] Required := by
  refine priced 10006 [(417,p 0xcb2625031271893094944a483c718838c2),(625,p 0x195494a04a4e24418820c2)] ?_
  decide +kernel

theorem step340225 : Forces 13 101 13 [3,1,0,7,0,6,5,9,12,0,8,2] [] Required := by
  refine priced 10002 [(833,p 0x326292294822394824418820c2),(834,p 0x1929491e314824418820c2)] ?_
  decide +kernel

theorem step340226 : Forces 13 101 13 [3,1,0,7,0,6,5,9,0,12,8,2] [] Required := by
  refine collision 5 8 9 11 20 ?_
  decide +kernel

theorem step244317 : Forces 13 101 12 [3,1,0,7,0,6,5,9,0,0,8,2] [] Required := by
  refine splitGap ?_ step340222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340223⟩, True.intro⟩, step340224⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340225⟩, step340226⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159943 : Forces 13 101 11 [3,1,0,7,0,6,5,9,0,0,8,2] [] Required := by
  refine advance 5 7 ?_ step244317
  decide +kernel

theorem step95414 : Forces 13 101 10 [3,1,0,7,0,6,5,9,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step159943
  decide +kernel

theorem step95415 : Forces 13 101 10 [3,1,0,7,0,6,5,0,9,0,8,2] [] Required := by
  refine priced 10002 [(667,p 0x1931492a4a0e25061e394824418820c2),(333,p 0x193149264a0e25061e394824418820c2),(333,p 0x193149264a0e21061e394824418820c2),(334,p 0x192949264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step340227 : Forces 13 101 13 [3,1,0,7,0,6,5,0,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step340228 : Forces 13 101 13 [3,1,12,7,0,6,5,0,0,9,8,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step340229 : Forces 13 101 13 [3,1,0,7,12,6,5,0,0,9,8,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step340230 : Forces 13 101 13 [3,1,0,7,0,6,5,12,0,9,8,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step340231 : Forces 13 101 13 [3,1,0,7,0,6,5,0,12,9,8,2] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step244318 : Forces 13 101 12 [3,1,0,7,0,6,5,0,0,9,8,2] [] Required := by
  refine splitGap ?_ step340227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340228⟩, True.intro⟩, step340229⟩, True.intro⟩, True.intro⟩, step340230⟩, step340231⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159944 : Forces 13 101 11 [3,1,0,7,0,6,5,0,0,9,8,2] [] Required := by
  refine advance 5 7 ?_ step244318
  decide +kernel

theorem step95416 : Forces 13 101 10 [3,1,0,7,0,6,5,0,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step159944
  decide +kernel

theorem step46513 : Forces 13 101 9 [3,1,0,7,0,6,5,0,0,0,8,2] [] Required := by
  refine splitGap ?_ step95411 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95412⟩, True.intro⟩, step95413⟩, True.intro⟩, True.intro⟩, step95414⟩, step95415⟩, step95416⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20365 : Forces 13 101 8 [3,1,0,7,0,6,5,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step46507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46508⟩, True.intro⟩, step46509⟩, True.intro⟩, True.intro⟩, step46510⟩, step46511⟩, step46512⟩, step46513⟩, True.intro⟩
  decide +kernel

theorem step46514 : Forces 13 101 9 [3,1,0,0,7,6,5,0,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e250610828f2c518828c2),(1,p 0x659653250710830d24418820c2),(1,p 0x32ca6990838b1c318818c2)] ?_
  decide +kernel

theorem step46515 : Forces 13 101 9 [3,1,8,0,7,6,5,0,0,0,0,2] [] Required := by
  refine priced 10003 [(435,p 0x659659290714830941478e41872083902),(869,p 0x196554c841c2908),(435,p 0x6555484202108),(870,p 0x6554c84202108)] ?_
  decide +kernel

theorem step46516 : Forces 13 101 9 [3,1,0,8,7,6,5,0,0,0,0,2] [] Required := by
  refine priced 33 [(1,p 0x659659290714830941442083c718838c2),(3,p 0x196594c941c420c24418820c2),(2,p 0xcaa9a2420e)] ?_
  decide +kernel

theorem step46517 : Forces 13 101 9 [3,1,0,0,7,6,5,8,0,0,0,2] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step95417 : Forces 13 101 10 [3,1,0,0,7,6,5,0,8,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step95418 : Forces 13 101 10 [3,1,9,0,7,6,5,0,8,0,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step95419 : Forces 13 101 10 [3,1,0,9,7,6,5,0,8,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x1964c524a948389418420a2c518828c2),(1,p 0x2e5294)] ?_
  decide +kernel

theorem step95420 : Forces 13 101 10 [3,1,0,0,7,6,5,9,8,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x659314918a40f2c518828c2),(1,p 0x32c98a48d24418820c2),(1,p 0xc98a50b1c318818c2)] ?_
  decide +kernel

theorem step95421 : Forces 13 101 10 [3,1,0,0,7,6,5,0,8,9,0,2] [] Required := by
  refine priced 10002 [(342,p 0x3262d4316932620e29061482933c718838c2),(85,p 0xc98b50b5a4990838d1c318818c2),(513,p 0x64c5a8990838d1c318818c2),(513,p 0x64c5a8990838b1c318818c2),(513,p 0x19316a10840b1c318818c2)] ?_
  decide +kernel

theorem step95422 : Forces 13 101 10 [3,1,0,0,7,6,5,0,8,0,9,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step46518 : Forces 13 101 9 [3,1,0,0,7,6,5,0,8,0,0,2] [] Required := by
  refine splitGap ?_ step95417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95418⟩, step95419⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95420⟩, True.intro⟩, step95421⟩, step95422⟩, True.intro⟩
  decide +kernel

theorem step46519 : Forces 13 101 9 [3,1,0,0,7,6,5,0,0,8,0,2] [] Required := by
  refine priced 10000 [(351,p 0x64c5a8cb2620e2d061482913c718838c2),(175,p 0x3262d4655250710830f24418820c2),(176,p 0x19316a2e990838d1c318818c2),(175,p 0x19316a2a890838d1c318818c2),(877,p 0x19316a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step95423 : Forces 13 101 10 [3,1,0,0,7,6,5,0,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step95424 : Forces 13 101 10 [3,1,9,0,7,6,5,0,0,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step95425 : Forces 13 101 10 [3,1,0,9,7,6,5,0,0,0,8,2] [] Required := by
  refine priced 10001 [(417,p 0x1965931071483094144a083c718838c2),(416,p 0xcb2a928388418420a2c518828c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step95426 : Forces 13 101 10 [3,1,0,0,7,6,5,9,0,0,8,2] [] Required := by
  refine priced 10000 [(1667,p 0x655252812938d1c318818c2),(1666,p 0x2e992940d1c318818c2)] ?_
  decide +kernel

theorem step340232 : Forces 13 101 13 [3,1,0,0,7,6,5,0,9,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step340233 : Forces 13 101 13 [3,1,12,0,7,6,5,0,9,0,8,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step340234 : Forces 13 101 13 [3,1,0,12,7,6,5,0,9,0,8,2] [] Required := by
  refine priced 10005 [(667,p 0xc98a4992d0714830941442083c718838c2),(2000,p 0x5294)] ?_
  decide +kernel

theorem step340235 : Forces 13 101 13 [3,1,0,0,7,6,5,12,9,0,8,2] [] Required := by
  refine priced 10002 [(96,p 0xc98a48c520628e314614a2933c718838c2),(385,p 0x64c5246290294714a3113c718830c2),(1057,p 0xc94a48b1c318818c2)] ?_
  decide +kernel

theorem step430282 : Forces 13 101 15 [3,1,0,0,7,6,5,0,9,12,8,2] [14] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step430283 : Forces 13 101 15 [3,1,14,0,7,6,5,0,9,12,8,2] [] Required := by
  refine collision 0 3 4 7 18 ?_
  decide +kernel

theorem step430284 : Forces 13 101 15 [3,1,0,14,7,6,5,0,9,12,8,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step430285 : Forces 13 101 15 [3,1,0,0,7,6,5,14,9,12,8,2] [] Required := by
  refine priced 3 [(1,p 0xb1c318818c2)] ?_
  decide +kernel

theorem step399138 : Forces 13 101 14 [3,1,0,0,7,6,5,0,9,12,8,2] [] Required := by
  refine splitGap ?_ step430282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step430283⟩, step430284⟩, True.intro⟩, True.intro⟩, True.intro⟩, step430285⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340236 : Forces 13 101 13 [3,1,0,0,7,6,5,0,9,12,8,2] [] Required := by
  refine advance 4 6 ?_ step399138
  decide +kernel

theorem step244319 : Forces 13 101 12 [3,1,0,0,7,6,5,0,9,0,8,2] [] Required := by
  refine splitGap ?_ step340232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340233⟩, step340234⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340235⟩, True.intro⟩, step340236⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159945 : Forces 13 101 11 [3,1,0,0,7,6,5,0,9,0,8,2] [] Required := by
  refine advance 5 7 ?_ step244319
  decide +kernel

theorem step95427 : Forces 13 101 10 [3,1,0,0,7,6,5,0,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step159945
  decide +kernel

theorem step95428 : Forces 13 101 10 [3,1,0,0,7,6,5,0,0,9,8,2] [] Required := by
  refine priced 2 [(1,p 0x1544841c58e18c4)] ?_
  decide +kernel

theorem step46520 : Forces 13 101 9 [3,1,0,0,7,6,5,0,0,0,8,2] [] Required := by
  refine splitGap ?_ step95423 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95424⟩, step95425⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95426⟩, step95427⟩, step95428⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20366 : Forces 13 101 8 [3,1,0,0,7,6,5,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step46514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46515⟩, step46516⟩, True.intro⟩, True.intro⟩, True.intro⟩, step46517⟩, step46518⟩, step46519⟩, step46520⟩, True.intro⟩
  decide +kernel

theorem step46521 : Forces 13 101 9 [3,1,0,0,0,6,5,7,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c4a4c44f2c518828c2),(1,p 0x6596494a04a4e3cd24418820c2),(1,p 0x32ca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step46522 : Forces 13 101 9 [3,1,8,0,0,6,5,7,0,0,0,2] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step46523 : Forces 13 101 9 [3,1,0,8,0,6,5,7,0,0,0,2] [] Required := by
  refine priced 10002 [(833,p 0x65964a4a04a4e252622394824418820c2),(834,p 0x32caa4a5025271e314824418820c2),(833,p 0x325294)] ?_
  decide +kernel

theorem step46524 : Forces 13 101 9 [3,1,0,0,8,6,5,7,0,0,0,2] [] Required := by
  refine priced 10007 [(137,p 0x65964c4a0624e312618929544818840c2),(99,p 0x65964c4a0624e2d2614929344818840c2),(137,p 0x65964c4a0624e2d261492933c718830c2),(1279,p 0xcb2992940b1c318818c2),(25,p 0x195494a42108),(162,p 0xc5ac4a52)] ?_
  decide +kernel

theorem step46525 : Forces 13 101 9 [3,1,0,0,0,6,5,7,8,0,0,2] [] Required := by
  refine priced 10002 [(121,p 0x659314918a40c51c628c4d344818838c2),(302,p 0x659314918a40a51c528c4cf2c518820c2),(755,p 0xcb262923cd24418820c2),(333,p 0x3252943491c318818c2)] ?_
  decide +kernel

theorem step95429 : Forces 13 101 10 [3,1,0,0,0,6,5,7,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step95430 : Forces 13 101 10 [3,1,9,0,0,6,5,7,0,8,0,2] [] Required := by
  refine priced 10007 [(216,p 0x3262d464c4a0524e29262689041882083902),(258,p 0x3262d454a4a04a4e25261e58841842082102),(431,p 0xc98b51525281a58841842082102),(259,p 0xc98b51525281a48841842082102),(733,p 0xc96b51525281a2108),(689,p 0xc96b51325281a2108)] ?_
  decide +kernel

theorem step95431 : Forces 13 101 10 [3,1,0,9,0,6,5,7,0,8,0,2] [] Required := by
  refine priced 10002 [(444,p 0x3262d464a4a0524e252622394824418820c2),(1112,p 0x19316a2a5250252722314824418820c2),(111,p 0x64c5a8a92940949c314a24418820c2),(1222,p 0x62d6)] ?_
  decide +kernel

theorem step95432 : Forces 13 101 10 [3,1,0,0,9,6,5,7,0,8,0,2] [] Required := by
  refine priced 10000 [(179,p 0x3262d464c4a0524e29261292913c718830c2),(178,p 0x3262d464c4a0524e292612929134618830c2),(1072,p 0x64c5a8a92940d1c318818c2),(714,p 0x64c5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step95433 : Forces 13 101 10 [3,1,0,0,0,6,5,7,9,8,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step95434 : Forces 13 101 10 [3,1,0,0,0,6,5,7,0,8,9,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step46526 : Forces 13 101 9 [3,1,0,0,0,6,5,7,0,8,0,2] [] Required := by
  refine splitGap ?_ step95429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95430⟩, step95431⟩, step95432⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95433⟩, True.intro⟩, step95434⟩, True.intro⟩
  decide +kernel

theorem step95435 : Forces 13 101 10 [3,1,0,0,0,6,5,7,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step95436 : Forces 13 101 10 [3,1,9,0,0,6,5,7,0,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step95437 : Forces 13 101 10 [3,1,0,9,0,6,5,7,0,0,8,2] [] Required := by
  refine priced 10002 [(833,p 0x1964a4a04a4e252622394824418820c2),(834,p 0xcaa4a5025271e314824418820c2),(833,p 0x5294)] ?_
  decide +kernel

theorem step95438 : Forces 13 101 10 [3,1,0,0,9,6,5,7,0,0,8,2] [] Required := by
  refine priced 10000 [(1667,p 0x655252812938d1c318818c2),(1666,p 0x2e992940d1c318818c2)] ?_
  decide +kernel

theorem step95439 : Forces 13 101 10 [3,1,0,0,0,6,5,7,9,0,8,2] [] Required := by
  refine priced 9999 [(222,p 0x19314918a40c51c5a8c4d134618830c2),(889,p 0x64c524529044d24418820c2),(667,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step95440 : Forces 13 101 10 [3,1,0,0,0,6,5,7,0,9,8,2] [] Required := by
  refine priced 10004 [(556,p 0xc96940a49c4a4c44f24418820c2),(2222,p 0x264a503491c318818c2),(1666,p 0x162108),(2223,p 0x2108)] ?_
  decide +kernel

theorem step46527 : Forces 13 101 9 [3,1,0,0,0,6,5,7,0,0,8,2] [] Required := by
  refine splitGap ?_ step95435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95436⟩, step95437⟩, step95438⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95439⟩, step95440⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20367 : Forces 13 101 8 [3,1,0,0,0,6,5,7,0,0,0,2] [] Required := by
  refine splitGap ?_ step46521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46522⟩, step46523⟩, step46524⟩, True.intro⟩, True.intro⟩, True.intro⟩, step46525⟩, step46526⟩, step46527⟩, True.intro⟩
  decide +kernel

theorem step46528 : Forces 13 101 9 [3,1,0,0,0,6,5,0,7,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c4a0c44f2c518828c2),(1,p 0xcb262924c941c420c3cd24418820c2),(1,p 0x19314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step46529 : Forces 13 101 9 [3,1,8,0,0,6,5,0,7,0,0,2] [] Required := by
  refine priced 10001 [(256,p 0x659314932520e29062678e41872083102),(513,p 0x65931492a4a0e25061e68841842082102),(257,p 0x6592d49264a0e21061e58841842082102),(512,p 0xcaa529221081a2108),(1283,p 0x3252942108162108)] ?_
  decide +kernel

theorem step46530 : Forces 13 101 9 [3,1,0,8,0,6,5,0,7,0,0,2] [] Required := by
  refine priced 9998 [(90,p 0x659314932620e29062649483c718838c2),(541,p 0x65931492a4a0e25061e39482c518820c2),(360,p 0x65931492a4a0e25061e394824418820c2),(360,p 0x65931492a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step95441 : Forces 13 101 10 [3,1,0,0,8,6,5,0,7,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step95442 : Forces 13 101 10 [3,1,9,0,8,6,5,0,7,0,0,2] [] Required := by
  refine priced 9998 [(714,p 0x32c98a499290714830941478c41862083102),(715,p 0x32a94a4884202108),(714,p 0x325294)] ?_
  decide +kernel

theorem step95443 : Forces 13 101 10 [3,1,0,9,8,6,5,0,7,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x1964c524a948389418420a2c518828c2),(1,p 0x2e5294)] ?_
  decide +kernel

theorem step95444 : Forces 13 101 10 [3,1,0,0,8,6,5,9,7,0,0,2] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step159946 : Forces 13 101 11 [3,1,0,0,8,6,5,0,7,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step159947 : Forces 13 101 11 [3,1,10,0,8,6,5,0,7,9,0,2] [] Required := by
  refine collision 1 3 5 7 11 ?_
  decide +kernel

theorem step159948 : Forces 13 101 11 [3,1,0,10,8,6,5,0,7,9,0,2] [] Required := by
  refine priced 50 [(1,p 0x19316a18b499310718830a4144a083c718830c2),(6,p 0x64c5a862d24c941c420c24418820c2),(2,p 0x5ad6)] ?_
  decide +kernel

theorem step159949 : Forces 13 101 11 [3,1,0,0,8,6,5,10,7,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step159950 : Forces 13 101 11 [3,1,0,0,8,6,5,0,7,9,10,2] [] Required := by
  refine collision 4 7 9 11 19 ?_
  decide +kernel

theorem step95445 : Forces 13 101 10 [3,1,0,0,8,6,5,0,7,9,0,2] [] Required := by
  refine splitGap ?_ step159946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159947⟩, step159948⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159949⟩, True.intro⟩, True.intro⟩, step159950⟩, True.intro⟩
  decide +kernel

theorem step95446 : Forces 13 101 10 [3,1,0,0,8,6,5,0,7,0,9,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step46531 : Forces 13 101 9 [3,1,0,0,8,6,5,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step95441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95442⟩, step95443⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95444⟩, True.intro⟩, step95445⟩, step95446⟩, True.intro⟩
  decide +kernel

theorem step46532 : Forces 13 101 9 [3,1,0,0,0,6,5,8,7,0,0,2] [] Required := by
  refine priced 10002 [(121,p 0x659314918a40c51c628c4d344818838c2),(302,p 0x659314918a40a51c528c4cf2c518820c2),(755,p 0xcb262923cd24418820c2),(333,p 0x3252943491c318818c2)] ?_
  decide +kernel

theorem step95447 : Forces 13 101 10 [3,1,0,0,0,6,5,0,7,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c4a0c44f2c518828c2),(1,p 0x64c5a862d24c941c420c3cd24418820c2),(1,p 0x19316a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step95448 : Forces 13 101 10 [3,1,9,0,0,6,5,0,7,8,0,2] [] Required := by
  refine priced 10000 [(172,p 0x3262d431692a520e29062278c41862082902),(115,p 0x3262d431692a520e25062268841842082102),(1035,p 0x3262d431692a4a0e21061e68841842082102),(1034,p 0x62d621081a2108)] ?_
  decide +kernel

theorem step95449 : Forces 13 101 10 [3,1,0,9,0,6,5,0,7,8,0,2] [] Required := by
  refine priced 10005 [(152,p 0x3262d4316932620e2d062a49483c718838c2),(227,p 0x3262d431692a520e25061e394824418820c2),(1060,p 0x3262d43169264a0e21061e314824418820c2),(303,p 0xc5ac294a)] ?_
  decide +kernel

theorem step95450 : Forces 13 101 10 [3,1,0,0,9,6,5,0,7,8,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step95451 : Forces 13 101 10 [3,1,0,0,0,6,5,9,7,8,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step95452 : Forces 13 101 10 [3,1,0,0,0,6,5,0,7,8,9,2] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step46533 : Forces 13 101 9 [3,1,0,0,0,6,5,0,7,8,0,2] [] Required := by
  refine splitGap ?_ step95447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95448⟩, step95449⟩, step95450⟩, True.intro⟩, True.intro⟩, step95451⟩, True.intro⟩, True.intro⟩, step95452⟩, True.intro⟩
  decide +kernel

theorem step95453 : Forces 13 101 10 [3,1,0,0,0,6,5,0,7,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step95454 : Forces 13 101 10 [3,1,9,0,0,6,5,0,7,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step95455 : Forces 13 101 10 [3,1,0,9,0,6,5,0,7,0,8,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step340237 : Forces 13 101 13 [3,1,0,0,9,6,5,0,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step340238 : Forces 13 101 13 [3,1,12,0,9,6,5,0,7,0,8,2] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step399139 : Forces 13 101 14 [3,1,0,12,9,6,5,0,7,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step399140 : Forces 13 101 14 [3,1,13,12,9,6,5,0,7,0,8,2] [] Required := by
  refine priced 20 [(1,p 0x64c524a9483894184a0a),(2,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step399141 : Forces 13 101 14 [3,1,0,12,9,6,5,13,7,0,8,2] [] Required := by
  refine collision 4 7 7 9 20 ?_
  decide +kernel

theorem step399142 : Forces 13 101 14 [3,1,0,12,9,6,5,0,7,13,8,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step340239 : Forces 13 101 13 [3,1,0,12,9,6,5,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step399139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step399140⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step399141⟩, True.intro⟩, step399142⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step340240 : Forces 13 101 13 [3,1,0,0,9,6,5,12,7,0,8,2] [] Required := by
  refine priced 20 [(1,p 0xc98a48c520628e314614a2933c718838c2),(1,p 0xc94a48b1c318818c2)] ?_
  decide +kernel

theorem step340241 : Forces 13 101 13 [3,1,0,0,9,6,5,0,7,12,8,2] [] Required := by
  refine collision 4 7 9 11 20 ?_
  decide +kernel

theorem step244320 : Forces 13 101 12 [3,1,0,0,9,6,5,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step340237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step340238⟩, step340239⟩, True.intro⟩, True.intro⟩, True.intro⟩, step340240⟩, True.intro⟩, step340241⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159951 : Forces 13 101 11 [3,1,0,0,9,6,5,0,7,0,8,2] [] Required := by
  refine advance 5 7 ?_ step244320
  decide +kernel

theorem step95456 : Forces 13 101 10 [3,1,0,0,9,6,5,0,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step159951
  decide +kernel

theorem step95457 : Forces 13 101 10 [3,1,0,0,0,6,5,9,7,0,8,2] [] Required := by
  refine priced 9999 [(222,p 0x19314918a40c51c5a8c4d134618830c2),(889,p 0x64c524529044d24418820c2),(667,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step95458 : Forces 13 101 10 [3,1,0,0,0,6,5,0,7,9,8,2] [] Required := by
  refine priced 11 [(1,p 0x54941c420c3cd24418820c2),(1,p 0x4c941c420c3cd24418818c2),(1,p 0x294a)] ?_
  decide +kernel

theorem step46534 : Forces 13 101 9 [3,1,0,0,0,6,5,0,7,0,8,2] [] Required := by
  refine splitGap ?_ step95453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95454⟩, step95455⟩, step95456⟩, True.intro⟩, True.intro⟩, step95457⟩, True.intro⟩, step95458⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20368 : Forces 13 101 8 [3,1,0,0,0,6,5,0,7,0,0,2] [] Required := by
  refine splitGap ?_ step46528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step46529⟩, step46530⟩, step46531⟩, True.intro⟩, True.intro⟩, step46532⟩, True.intro⟩, step46533⟩, step46534⟩, True.intro⟩
  decide +kernel

end Pure13L101
