import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7124 : Forces 13 101 7 [1,0,0,3,0,4,5,0,0,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x1965964941c4a0c4472905962882),(1,p 0x196594c941c420c3c62904922082),(1,p 0xcb29a6420e34529038e1882)] ?_
  decide +kernel

theorem step7125 : Forces 13 101 7 [1,6,0,3,0,4,5,0,0,0,0,2] [] Required := by
  refine priced 10003 [(556,p 0xcb2caa4a0e25061e394824418820c2),(1111,p 0xcb2ba64a0e21061e394824418820c2),(555,p 0x64a5284210)] ?_
  decide +kernel

theorem step7126 : Forces 13 101 7 [1,0,6,3,0,4,5,0,0,0,0,2] [] Required := by
  refine collision 2 4 5 7 9 ?_
  decide +kernel

theorem step7127 : Forces 13 101 7 [1,0,0,3,6,4,5,0,0,0,0,2] [] Required := by
  refine collision 3 5 5 7 9 ?_
  decide +kernel

theorem step7128 : Forces 13 101 7 [1,0,0,3,0,4,5,6,0,0,0,2] [] Required := by
  refine priced 9999 [(200,p 0xcb2c98940c49c624c4c92908a24082),(400,p 0xcb2c98940a49c524c4482906922082),(533,p 0x6594c94a04a4e3452904922082),(800,p 0x19294a0a1082)] ?_
  decide +kernel

theorem step7129 : Forces 13 101 7 [1,0,0,3,0,4,5,0,6,0,0,2] [] Required := by
  refine priced 10000 [(133,p 0xcb2629264b41c520c4c929079e3882),(400,p 0xcb2629254941c4a0c4472904922082),(934,p 0xcb262924c941c420c3c62904922082)] ?_
  decide +kernel

theorem step15524 : Forces 13 101 8 [1,0,0,3,0,4,5,0,0,6,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51964941c4a0c4472905962882),(1,p 0xc98b5194c941c420c3c62904922082),(1,p 0x64c5a89a6420e34529038e1882)] ?_
  decide +kernel

theorem step15525 : Forces 13 101 8 [1,7,0,3,0,4,5,0,0,6,0,2] [] Required := by
  refine priced 10000 [(77,p 0x64c5a8cb2620e31062a494844718838c2),(1000,p 0x64c5a8caa4a0e21061e394824418820c2),(77,p 0x64c5a8ca6420e21061e394824418820c2),(384,p 0x64c5a8aa6420e21061e314824418820c2),(539,p 0xc5ac4210)] ?_
  decide +kernel

theorem step15526 : Forces 13 101 8 [1,0,7,3,0,4,5,0,0,6,0,2] [] Required := by
  refine priced 9998 [(169,p 0x64c5a8cb2620e310626414820a31e3882),(106,p 0x64c5a8cb2520e290622414820a31e3882),(975,p 0x3262d4653250710830f18a4122082),(424,p 0x325ad421080a1082)] ?_
  decide +kernel

theorem step15527 : Forces 13 101 8 [1,0,0,3,7,4,5,0,0,6,0,2] [] Required := by
  refine priced 9998 [(45,p 0x64c5a8cb25a0e2d0612828841079a3082),(128,p 0x64c5a8cb25a0e2d0610828841069a3082),(45,p 0x3262d4659290714830841469a3082),(21,p 0x3262d465921071083084146922082),(12,p 0x3262d465921071083084144922082),(145,p 0x19316a32c9083884184922082),(160,p 0x19316a32a9083884184922082),(602,p 0x19316a2ea9083884184922082),(21,p 0x19316a2ea90838841848e1882),(157,p 0x19316a2ea90838841838e1882),(20,p 0x19316a2e990838841838e1882),(140,p 0x19316a2e890838841838e1882),(66,p 0x19316a26890838841838e1882),(140,p 0x3262d44c842038e1882)] ?_
  decide +kernel

theorem step15528 : Forces 13 101 8 [1,0,0,3,0,4,5,7,0,6,0,2] [] Required := by
  refine priced 10003 [(676,p 0x64c5a8c98940b49c524c4482907962882),(405,p 0x19316a2a4a503452904922082),(68,p 0x64c5a848a1082),(1013,p 0x316b0a1082)] ?_
  decide +kernel

theorem step15529 : Forces 13 101 8 [1,0,0,3,0,4,5,0,7,6,0,2] [] Required := by
  refine priced 10002 [(463,p 0x64c5a862d254a41c4a0c4472905922082),(93,p 0x64c5a862d24c941c420c3c72904922082),(1018,p 0x64c5a862d24c941c420c3c62904922082),(93,p 0x3262d4316926420e3c629038a1082)] ?_
  decide +kernel

theorem step15530 : Forces 13 101 8 [1,0,0,3,0,4,5,0,0,6,7,2] [] Required := by
  refine collision 5 7 10 12 9 ?_
  decide +kernel

theorem step7130 : Forces 13 101 7 [1,0,0,3,0,4,5,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step15524 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step15525⟩, step15526⟩, True.intro⟩, step15527⟩, True.intro⟩, True.intro⟩, step15528⟩, step15529⟩, True.intro⟩, step15530⟩, True.intro⟩
  decide +kernel

theorem step15531 : Forces 13 101 8 [1,0,0,3,0,4,5,0,0,0,6,2] [7] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c4472905962882),(1,p 0x6594c941c420c3c62904922082),(1,p 0x329a6420e34529038e1882)] ?_
  decide +kernel

theorem step15532 : Forces 13 101 8 [1,7,0,3,0,4,5,0,0,0,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step15533 : Forces 13 101 8 [1,0,7,3,0,4,5,0,0,0,6,2] [] Required := by
  refine priced 10002 [(417,p 0x32caa4a0e25061e314818a3122082),(833,p 0x32caa4a0e21061e314818a3122082),(417,p 0x194d3210710830d14a4122082),(416,p 0x4210)] ?_
  decide +kernel

theorem step15534 : Forces 13 101 8 [1,0,0,3,7,4,5,0,0,0,6,2] [] Required := by
  refine priced 9999 [(110,p 0x32cb25a0e250612828941079a3082),(659,p 0x32cb24a0e250610828841069a3082),(660,p 0x194c842038a1082),(439,p 0x5d321080a1082),(55,p 0x25290a1082)] ?_
  decide +kernel

theorem step15535 : Forces 13 101 8 [1,0,0,3,0,4,5,7,0,0,6,2] [] Required := by
  refine priced 10001 [(267,p 0x32c98940c49c624c4c929089e3882),(535,p 0x32c94940949c4a4c3c72905922082),(305,p 0xcaa4a503452904922082),(76,p 0xc52848a1082),(802,p 0x294a0a1082)] ?_
  decide +kernel

theorem step15536 : Forces 13 101 8 [1,0,0,3,0,4,5,0,7,0,6,2] [] Required := by
  refine priced 10002 [(196,p 0x32629264c41c5a0c4c929079e3882),(196,p 0x32629254941c4a0c4472904922082),(981,p 0x3262924c941c420c3c62904922082)] ?_
  decide +kernel

theorem step134444 : Forces 13 101 11 [1,0,0,3,0,4,5,0,0,7,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c4472905962882),(1,p 0x194c941c420c3c62904922082),(1,p 0x9a6420e34529038e1882)] ?_
  decide +kernel

theorem step134445 : Forces 13 101 11 [1,10,0,3,0,4,5,0,0,7,6,2] [] Required := by
  refine priced 10002 [(1667,p 0xca64a0e21061e394824418820c2),(1666,p 0x4210)] ?_
  decide +kernel

theorem step134446 : Forces 13 101 11 [1,0,10,3,0,4,5,0,0,7,6,2] [] Required := by
  refine collision 2 4 9 11 13 ?_
  decide +kernel

theorem step134447 : Forces 13 101 11 [1,0,0,3,10,4,5,0,0,7,6,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step134448 : Forces 13 101 11 [1,0,0,3,0,4,5,10,0,7,6,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step134449 : Forces 13 101 11 [1,0,0,3,0,4,5,0,10,7,6,2] [] Required := by
  refine priced 10002 [(222,p 0x5ca41c4a0c3c72904922082),(334,p 0x4c941c420c3c72904922082),(1000,p 0x4c941c420c3c62904922082),(333,p 0x4c841c420c3c629048a1082)] ?_
  decide +kernel

theorem step74558 : Forces 13 101 10 [1,0,0,3,0,4,5,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step134444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step134445⟩, step134446⟩, True.intro⟩, step134447⟩, True.intro⟩, True.intro⟩, step134448⟩, step134449⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34919 : Forces 13 101 9 [1,0,0,3,0,4,5,0,0,7,6,2] [] Required := by
  refine advance 5 7 ?_ step74558
  decide +kernel

theorem step15537 : Forces 13 101 8 [1,0,0,3,0,4,5,0,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step34919
  decide +kernel

theorem step7131 : Forces 13 101 7 [1,0,0,3,0,4,5,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step15531 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step15532⟩, step15533⟩, True.intro⟩, step15534⟩, True.intro⟩, True.intro⟩, step15535⟩, step15536⟩, step15537⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2865 : Forces 13 101 6 [1,0,0,3,0,4,5,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step7124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step7125⟩, step7126⟩, True.intro⟩, step7127⟩, True.intro⟩, True.intro⟩, step7128⟩, step7129⟩, step7130⟩, step7131⟩, True.intro⟩
  decide +kernel

theorem step7132 : Forces 13 101 7 [1,0,0,3,0,4,0,5,0,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x1965931282649cc4472905962882),(1,p 0x1965925282641cc3c62904922082),(1,p 0x1965325282239cc34529038e1882)] ?_
  decide +kernel

theorem step34920 : Forces 13 101 9 [1,6,0,3,0,4,0,5,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e62239482c518828c2),(1,p 0xcb2c92941320e61e314824418820c2),(1,p 0xcb299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step34921 : Forces 13 101 9 [1,6,8,3,0,4,0,5,0,0,0,2] [] Required := by
  refine priced 10000 [(357,p 0x65964c4a0a9473111ca40c51862883142),(357,p 0xcb2a94941320e61a2948),(1429,p 0xcb299294111ce61a2948)] ?_
  decide +kernel

theorem step34922 : Forces 13 101 9 [1,6,0,3,8,4,0,5,0,0,0,2] [] Required := by
  refine priced 9997 [(417,p 0x65964c4a0a94730939441c834618830c2),(416,p 0x65964c4a0a92730839441c834618830c2),(1250,p 0x2e5294)] ?_
  decide +kernel

theorem step74559 : Forces 13 101 10 [1,6,0,3,0,4,8,5,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e25262239482c518828c2),(1,p 0x32cb24a5025271e314824418820c2),(1,p 0x1965325281a29481c318818c2)] ?_
  decide +kernel

theorem step74560 : Forces 13 101 10 [1,6,9,3,0,4,8,5,0,0,0,2] [] Required := by
  refine collision 2 4 5 7 12 ?_
  decide +kernel

theorem step74561 : Forces 13 101 10 [1,6,0,3,9,4,8,5,0,0,0,2] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step74562 : Forces 13 101 10 [1,6,0,3,0,4,8,5,9,0,0,2] [] Required := by
  refine priced 9996 [(270,p 0x32c98a48c520628e29462649483c618830c2),(1081,p 0xcb25a9229481e314824418820c2)] ?_
  decide +kernel

theorem step74563 : Forces 13 101 10 [1,6,0,3,0,4,8,5,0,9,0,2] [] Required := by
  refine priced 9996 [(222,p 0x3262d464c4a05a4e29262241483c618830c2),(222,p 0x3262d464c4a0524e292622414834418820c2),(889,p 0x19316a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step134450 : Forces 13 101 11 [1,6,0,3,0,4,8,5,0,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step134451 : Forces 13 101 11 [1,6,10,3,0,4,8,5,0,0,9,2] [] Required := by
  refine collision 2 4 6 8 13 ?_
  decide +kernel

theorem step134452 : Forces 13 101 11 [1,6,0,3,10,4,8,5,0,0,9,2] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step134453 : Forces 13 101 11 [1,6,0,3,0,4,8,5,10,0,9,2] [] Required := by
  refine priced 9996 [(106,p 0xc98a48c520628e314626494844718838c2),(958,p 0x32629229481e394824418820c2),(425,p 0x1929491e314824418820c2)] ?_
  decide +kernel

theorem step418191 : Forces 13 101 15 [1,6,0,3,0,4,8,5,0,10,9,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step418192 : Forces 13 101 15 [1,6,14,3,0,4,8,5,0,10,9,2] [] Required := by
  refine collision 0 3 9 12 21 ?_
  decide +kernel

theorem step418193 : Forces 13 101 15 [1,6,0,3,14,4,8,5,0,10,9,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step418194 : Forces 13 101 15 [1,6,0,3,0,4,8,5,14,10,9,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step376986 : Forces 13 101 14 [1,6,0,3,0,4,8,5,0,10,9,2] [] Required := by
  refine splitGap ?_ step418191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418192⟩, True.intro⟩, step418193⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418194⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303321 : Forces 13 101 13 [1,6,0,3,0,4,8,5,0,10,9,2] [] Required := by
  refine advance 6 8 ?_ step376986
  decide +kernel

theorem step210732 : Forces 13 101 12 [1,6,0,3,0,4,8,5,0,10,9,2] [] Required := by
  refine advance 5 7 ?_ step303321
  decide +kernel

theorem step134454 : Forces 13 101 11 [1,6,0,3,0,4,8,5,0,10,9,2] [] Required := by
  refine advance 10 12 ?_ step210732
  decide +kernel

theorem step74564 : Forces 13 101 10 [1,6,0,3,0,4,8,5,0,0,9,2] [] Required := by
  refine splitGap ?_ step134450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134451⟩, True.intro⟩, step134452⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134453⟩, step134454⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34923 : Forces 13 101 9 [1,6,0,3,0,4,8,5,0,0,0,2] [] Required := by
  refine splitGap ?_ step74559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74560⟩, True.intro⟩, step74561⟩, True.intro⟩, True.intro⟩, True.intro⟩, step74562⟩, step74563⟩, step74564⟩, True.intro⟩
  decide +kernel

theorem step34924 : Forces 13 101 9 [1,6,0,3,0,4,0,5,8,0,0,2] [] Required := by
  refine priced 10004 [(556,p 0x659314918a41528e622414834618830c2),(370,p 0x659314916a41324e61a314824418820c2),(185,p 0x659294914a41324e61a314824418820c2)] ?_
  decide +kernel

theorem step74565 : Forces 13 101 10 [1,6,0,3,0,4,0,5,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step74566 : Forces 13 101 10 [1,6,9,3,0,4,0,5,0,8,0,2] [] Required := by
  refine priced 10001 [(278,p 0x3262d464c4a0a9473111ca40c51862883142),(555,p 0x64c5a8a94941320e61a3148),(1389,p 0x64c5a899294111ce61a2948)] ?_
  decide +kernel

theorem step74567 : Forces 13 101 10 [1,6,0,3,9,4,0,5,0,8,0,2] [] Required := by
  refine priced 9998 [(167,p 0x3262d464c4a0c94730939449c834618830c2),(666,p 0x3262d464c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step74568 : Forces 13 101 10 [1,6,0,3,0,4,9,5,0,8,0,2] [] Required := by
  refine priced 10001 [(625,p 0x3262d464c4a0524e292622414834518828c2),(313,p 0x19316a2a525025271a314824418820c2),(312,p 0xc98b51525281a314824418820c2)] ?_
  decide +kernel

theorem step74569 : Forces 13 101 10 [1,6,0,3,0,4,0,5,9,8,0,2] [] Required := by
  refine priced 10001 [(667,p 0x3262d4316918b41524e622394834518828c2),(133,p 0x3262d4316918b41524e62239482c418820c2),(400,p 0x3262d4316916b41320e61a314824418820c2)] ?_
  decide +kernel

theorem step134455 : Forces 13 101 11 [1,6,0,3,0,4,0,5,0,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step134456 : Forces 13 101 11 [1,6,10,3,0,4,0,5,0,8,9,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step134457 : Forces 13 101 11 [1,6,0,3,10,4,0,5,0,8,9,2] [] Required := by
  refine collision 3 6 9 11 17 ?_
  decide +kernel

theorem step134458 : Forces 13 101 11 [1,6,0,3,0,4,10,5,0,8,9,2] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step134459 : Forces 13 101 11 [1,6,0,3,0,4,0,5,10,8,9,2] [] Required := by
  refine priced 17 [(1,p 0x1524e622394834518828c2),(1,p 0x1324e61e31482c418820c2)] ?_
  decide +kernel

theorem step74570 : Forces 13 101 10 [1,6,0,3,0,4,0,5,0,8,9,2] [] Required := by
  refine splitGap ?_ step134455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134456⟩, True.intro⟩, step134457⟩, True.intro⟩, step134458⟩, True.intro⟩, step134459⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34925 : Forces 13 101 9 [1,6,0,3,0,4,0,5,0,8,0,2] [] Required := by
  refine splitGap ?_ step74565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74566⟩, True.intro⟩, step74567⟩, True.intro⟩, step74568⟩, True.intro⟩, step74569⟩, True.intro⟩, step74570⟩, True.intro⟩
  decide +kernel

theorem step74571 : Forces 13 101 10 [1,6,0,3,0,4,0,5,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step74572 : Forces 13 101 10 [1,6,9,3,0,4,0,5,0,0,8,2] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step74573 : Forces 13 101 10 [1,6,0,3,9,4,0,5,0,0,8,2] [] Required := by
  refine priced 10006 [(313,p 0x1964c4a0a92730839441c834618830c2),(312,p 0x1964c4a0a92730839441c834518828c2),(313,p 0x1964b4a0992730839441c834518828c2),(312,p 0x2a4a52)] ?_
  decide +kernel

theorem step210733 : Forces 13 101 12 [1,6,0,3,0,4,9,5,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step210734 : Forces 13 101 12 [1,6,11,3,0,4,9,5,0,0,8,2] [] Required := by
  refine collision 2 4 6 8 14 ?_
  decide +kernel

theorem step210735 : Forces 13 101 12 [1,6,0,3,11,4,9,5,0,0,8,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step210736 : Forces 13 101 12 [1,6,0,3,0,4,9,5,11,0,8,2] [] Required := by
  refine priced 10000 [(263,p 0xc98a48c520628e31462649483c618830c2),(263,p 0xc98a48c520528e29462241482c418820c2),(790,p 0x1929491a314824418820c2)] ?_
  decide +kernel

theorem step303322 : Forces 13 101 13 [1,6,0,3,0,4,9,5,0,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step303323 : Forces 13 101 13 [1,6,12,3,0,4,9,5,0,11,8,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step303324 : Forces 13 101 13 [1,6,0,3,12,4,9,5,0,11,8,2] [] Required := by
  refine collision 3 6 9 11 19 ?_
  decide +kernel

theorem step303325 : Forces 13 101 13 [1,6,0,3,0,4,9,5,12,11,8,2] [] Required := by
  refine priced 10001 [(471,p 0x22414834518828c2),(117,p 0x1e39482c518820c2),(118,p 0x1e39482c418820c2),(235,p 0x1e314824418820c2),(353,p 0x1a314824418820c2)] ?_
  decide +kernel

theorem step210737 : Forces 13 101 12 [1,6,0,3,0,4,9,5,0,11,8,2] [] Required := by
  refine splitGap ?_ step303322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303323⟩, True.intro⟩, step303324⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303325⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134460 : Forces 13 101 11 [1,6,0,3,0,4,9,5,0,0,8,2] [] Required := by
  refine splitGap ?_ step210733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210734⟩, True.intro⟩, step210735⟩, True.intro⟩, True.intro⟩, True.intro⟩, step210736⟩, step210737⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74574 : Forces 13 101 10 [1,6,0,3,0,4,9,5,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step134460
  decide +kernel

theorem step210738 : Forces 13 101 12 [1,6,0,3,0,4,0,5,9,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step210739 : Forces 13 101 12 [1,6,11,3,0,4,0,5,9,0,8,2] [] Required := by
  refine collision 2 4 7 9 14 ?_
  decide +kernel

theorem step210740 : Forces 13 101 12 [1,6,0,3,11,4,0,5,9,0,8,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step210741 : Forces 13 101 12 [1,6,0,3,0,4,11,5,9,0,8,2] [] Required := by
  refine priced 10001 [(400,p 0xc98a48c520628e31462649483c618830c2),(267,p 0x32629229481a314824418820c2),(533,p 0x1929491a314824418820c2)] ?_
  decide +kernel

theorem step210742 : Forces 13 101 12 [1,6,0,3,0,4,0,5,9,11,8,2] [] Required := by
  refine priced 49 [(1,p 0x1524e622414834618830c2),(2,p 0x1324e61e394834418820c2),(1,p 0x1324e61e39482c418820c2),(2,p 0x1324e61e31482c418820c2)] ?_
  decide +kernel

theorem step134461 : Forces 13 101 11 [1,6,0,3,0,4,0,5,9,0,8,2] [] Required := by
  refine splitGap ?_ step210738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210739⟩, True.intro⟩, step210740⟩, True.intro⟩, step210741⟩, True.intro⟩, True.intro⟩, step210742⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74575 : Forces 13 101 10 [1,6,0,3,0,4,0,5,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step134461
  decide +kernel

theorem step210743 : Forces 13 101 12 [1,6,0,3,0,4,0,5,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step210744 : Forces 13 101 12 [1,6,11,3,0,4,0,5,0,9,8,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step210745 : Forces 13 101 12 [1,6,0,3,11,4,0,5,0,9,8,2] [] Required := by
  refine priced 10004 [(217,p 0x64c4a0a94730939441c834618830c2),(435,p 0x64c4a0a92730839441c834618830c2),(218,p 0x64c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step303326 : Forces 13 101 13 [1,6,0,3,0,4,11,5,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step303327 : Forces 13 101 13 [1,6,12,3,0,4,11,5,0,9,8,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step303328 : Forces 13 101 13 [1,6,0,3,12,4,11,5,0,9,8,2] [] Required := by
  refine collision 3 6 9 12 19 ?_
  decide +kernel

theorem step303329 : Forces 13 101 13 [1,6,0,3,0,4,11,5,12,9,8,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step210746 : Forces 13 101 12 [1,6,0,3,0,4,11,5,0,9,8,2] [] Required := by
  refine splitGap ?_ step303326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303327⟩, True.intro⟩, step303328⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303329⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303330 : Forces 13 101 13 [1,6,0,3,0,4,0,5,11,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step303331 : Forces 13 101 13 [1,6,12,3,0,4,0,5,11,9,8,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step303332 : Forces 13 101 13 [1,6,0,3,12,4,0,5,11,9,8,2] [] Required := by
  refine collision 3 6 9 12 19 ?_
  decide +kernel

theorem step303333 : Forces 13 101 13 [1,6,0,3,0,4,12,5,11,9,8,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step210747 : Forces 13 101 12 [1,6,0,3,0,4,0,5,11,9,8,2] [] Required := by
  refine splitGap ?_ step303330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303331⟩, True.intro⟩, step303332⟩, True.intro⟩, step303333⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134462 : Forces 13 101 11 [1,6,0,3,0,4,0,5,0,9,8,2] [] Required := by
  refine splitGap ?_ step210743 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210744⟩, True.intro⟩, step210745⟩, True.intro⟩, step210746⟩, True.intro⟩, step210747⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74576 : Forces 13 101 10 [1,6,0,3,0,4,0,5,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step134462
  decide +kernel

theorem step34926 : Forces 13 101 9 [1,6,0,3,0,4,0,5,0,0,8,2] [] Required := by
  refine splitGap ?_ step74571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74572⟩, True.intro⟩, step74573⟩, True.intro⟩, step74574⟩, True.intro⟩, step74575⟩, step74576⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15538 : Forces 13 101 8 [1,6,0,3,0,4,0,5,0,0,0,2] [] Required := by
  refine splitGap ?_ step34920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34921⟩, True.intro⟩, step34922⟩, True.intro⟩, step34923⟩, True.intro⟩, step34924⟩, step34925⟩, step34926⟩, True.intro⟩
  decide +kernel

theorem step7133 : Forces 13 101 7 [1,6,0,3,0,4,0,5,0,0,0,2] [] Required := by
  refine advance 0 2 ?_ step15538
  decide +kernel

theorem step7134 : Forces 13 101 7 [1,0,6,3,0,4,0,5,0,0,0,2] [] Required := by
  refine priced 10001 [(110,p 0xcb2c98941930e626414820a31a3082),(206,p 0xcb2c98941324e61e314818a3122082),(137,p 0xcb2c98941320e61e314818a3122082),(206,p 0xcb2c94941320e61e314818a3122082),(165,p 0xcb2a94941320e61e314818a3122082),(138,p 0xcb2a94941320e61a314818a3122082),(206,p 0xcb2a94941320e61a314814a3122082),(425,p 0x6594c94a0890730d14a4122082)] ?_
  decide +kernel

theorem step7135 : Forces 13 101 7 [1,0,0,3,6,4,0,5,0,0,0,2] [] Required := by
  refine priced 5000 [(17,p 0xcb2c98941930e614728a39089e3882),(394,p 0xcb2c98941524e610728839069a3082),(257,p 0x3262941ce70a1082)] ?_
  decide +kernel

theorem step7136 : Forces 13 101 7 [1,0,0,3,0,4,6,5,0,0,0,2] [] Required := by
  refine priced 9999 [(200,p 0xcb2c98940c49c624c4c92908a24082),(400,p 0xcb2c98940a49c524c4482906922082),(533,p 0x6594c94a04a4e3452904922082),(800,p 0x19294a0a1082)] ?_
  decide +kernel

theorem step7137 : Forces 13 101 7 [1,0,0,3,0,4,0,5,6,0,0,2] [] Required := by
  refine priced 10002 [(286,p 0xcb2629231482a51cc4c829069a3082),(571,p 0xcb2629231482649cc3c72906922082),(286,p 0xcb25a9229482649cc3462904922082),(857,p 0x316b0a1082)] ?_
  decide +kernel

theorem step15539 : Forces 13 101 8 [1,0,0,3,0,4,0,5,0,6,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc4472905962882),(1,p 0xc98b51925282641cc3c62904922082),(1,p 0xc98b51325282239cc34529038e1882)] ?_
  decide +kernel

theorem step74577 : Forces 13 101 10 [1,7,0,3,0,4,0,5,0,6,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step74578 : Forces 13 101 10 [1,7,9,3,0,4,0,5,0,6,0,2] [] Required := by
  refine priced 10000 [(270,p 0x3262d464c4a0a94731120a40e51862883142),(271,p 0x3262d464c4a099273111ca40a51852882942),(810,p 0x64c5a8a94941320e61a3148)] ?_
  decide +kernel

theorem step74579 : Forces 13 101 10 [1,7,0,3,9,4,0,5,0,6,0,2] [] Required := by
  refine priced 9998 [(167,p 0x3262d464c4a0c94730939449c834618830c2),(666,p 0x3262d464c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step74580 : Forces 13 101 10 [1,7,0,3,0,4,9,5,0,6,0,2] [] Required := by
  refine priced 16 [(1,p 0x3262d464c4a0524e292622414834518828c2),(1,p 0xc98b51529281a314824418820c2)] ?_
  decide +kernel

theorem step74581 : Forces 13 101 10 [1,7,0,3,0,4,0,5,9,6,0,2] [] Required := by
  refine priced 10001 [(667,p 0x3262d4316918b41524e622394834518828c2),(133,p 0x3262d4316918b41524e62239482c418820c2),(400,p 0x3262d4316916b41320e61a314824418820c2)] ?_
  decide +kernel

theorem step134463 : Forces 13 101 11 [1,7,0,3,0,4,0,5,0,6,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step134464 : Forces 13 101 11 [1,7,10,3,0,4,0,5,0,6,9,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step134465 : Forces 13 101 11 [1,7,0,3,10,4,0,5,0,6,9,2] [] Required := by
  refine collision 3 6 9 12 17 ?_
  decide +kernel

theorem step134466 : Forces 13 101 11 [1,7,0,3,0,4,10,5,0,6,9,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step134467 : Forces 13 101 11 [1,7,0,3,0,4,0,5,10,6,9,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step74582 : Forces 13 101 10 [1,7,0,3,0,4,0,5,0,6,9,2] [] Required := by
  refine splitGap ?_ step134463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134464⟩, True.intro⟩, step134465⟩, True.intro⟩, step134466⟩, True.intro⟩, step134467⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34927 : Forces 13 101 9 [1,7,0,3,0,4,0,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step74577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74578⟩, True.intro⟩, step74579⟩, True.intro⟩, step74580⟩, True.intro⟩, step74581⟩, True.intro⟩, step74582⟩, True.intro⟩
  decide +kernel

theorem step15540 : Forces 13 101 8 [1,7,0,3,0,4,0,5,0,6,0,2] [] Required := by
  refine advance 0 2 ?_ step34927
  decide +kernel

theorem step15541 : Forces 13 101 8 [1,0,7,3,0,4,0,5,0,6,0,2] [] Required := by
  refine priced 10004 [(156,p 0x64c5a8c98941528e62241481ca31a3082),(313,p 0x64c5a8c98941528e61e314818a3122082),(1094,p 0x64c5a8a94941120e61a314814a3122082)] ?_
  decide +kernel

theorem step15542 : Forces 13 101 8 [1,0,0,3,7,4,0,5,0,6,0,2] [] Required := by
  refine priced 10000 [(833,p 0x64c5a8c98941524e610728839069a3082),(834,p 0x3262d41ce70a1082)] ?_
  decide +kernel

theorem step15543 : Forces 13 101 8 [1,0,0,3,0,4,7,5,0,6,0,2] [] Required := by
  refine priced 10003 [(676,p 0x64c5a8c98940b49c524c4482907962882),(405,p 0x19316a2a4a503452904922082),(68,p 0x64c5a848a1082),(1013,p 0x316b0a1082)] ?_
  decide +kernel

theorem step15544 : Forces 13 101 8 [1,0,0,3,0,4,0,5,7,6,0,2] [] Required := by
  refine priced 10000 [(667,p 0x64c5a862d231682649cc4472905962882),(666,p 0x3262d431692641cc3c62904922082)] ?_
  decide +kernel

theorem step34928 : Forces 13 101 9 [1,0,0,3,0,4,0,5,0,6,7,2] [8] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step34929 : Forces 13 101 9 [1,8,0,3,0,4,0,5,0,6,7,2] [] Required := by
  refine collision 0 2 10 12 9 ?_
  decide +kernel

theorem step34930 : Forces 13 101 9 [1,0,8,3,0,4,0,5,0,6,7,2] [] Required := by
  refine priced 10000 [(172,p 0xc98941930e622414820a31a3082),(345,p 0xc98941320e622314818a3122082),(345,p 0xc94941120e61e314818a3122082),(690,p 0x5494a0890730d14a4122082)] ?_
  decide +kernel

theorem step34931 : Forces 13 101 9 [1,0,0,3,8,4,0,5,0,6,7,2] [] Required := by
  refine collision 3 6 9 12 15 ?_
  decide +kernel

theorem step34932 : Forces 13 101 9 [1,0,0,3,0,4,8,5,0,6,7,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step34933 : Forces 13 101 9 [1,0,0,3,0,4,0,5,8,6,7,2] [] Required := by
  refine collision 7 9 9 11 13 ?_
  decide +kernel

theorem step15545 : Forces 13 101 8 [1,0,0,3,0,4,0,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step34928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step34929⟩, step34930⟩, True.intro⟩, step34931⟩, True.intro⟩, step34932⟩, True.intro⟩, step34933⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7138 : Forces 13 101 7 [1,0,0,3,0,4,0,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step15539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step15540⟩, step15541⟩, True.intro⟩, step15542⟩, True.intro⟩, step15543⟩, True.intro⟩, step15544⟩, True.intro⟩, step15545⟩, True.intro⟩
  decide +kernel

theorem step15546 : Forces 13 101 8 [1,0,0,3,0,4,0,5,0,0,6,2] [7] Required := by
  refine priced 18 [(1,p 0x65931282649cc4472905962882),(1,p 0x65925282641cc3c62904922082),(1,p 0x65325282239cc34529038e1882)] ?_
  decide +kernel

theorem step15547 : Forces 13 101 8 [1,7,0,3,0,4,0,5,0,0,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step15548 : Forces 13 101 8 [1,0,7,3,0,4,0,5,0,0,6,2] [] Required := by
  refine priced 10002 [(1042,p 0x32c94941324e61e314818a3122082),(416,p 0x32a92941120e61a314814a3122082),(209,p 0x194c94a0890730d14a4122082),(208,p 0xa52839ce)] ?_
  decide +kernel

theorem step15549 : Forces 13 101 8 [1,0,0,3,7,4,0,5,0,0,6,2] [] Required := by
  refine priced 10003 [(57,p 0x32c98941924e61272883906962882),(227,p 0x32c98941720e61072883906962882),(511,p 0x32c98941320e61072883906962882),(228,p 0x32c98941320e61072873905962882),(57,p 0x324a5220e70a1082),(170,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step15550 : Forces 13 101 8 [1,0,0,3,0,4,7,5,0,0,6,2] [] Required := by
  refine priced 10004 [(417,p 0x32c98940c49c624c4c929089e3882),(104,p 0x32c98940c49c624c44829089a3082),(104,p 0x6494a448a1082),(729,p 0x5494a448a1082),(104,p 0xa52848a1082),(1042,p 0x294a0a1082)] ?_
  decide +kernel

theorem step15551 : Forces 13 101 8 [1,0,0,3,0,4,0,5,7,0,6,2] [] Required := by
  refine priced 10001 [(223,p 0x32629231482e51cc4c929079a3082),(179,p 0x32629231482a49cc4c829069a3082),(669,p 0x3262922d482649cc3462905922082),(45,p 0x1929492649cc3462904922082),(848,p 0xa1082)] ?_
  decide +kernel

theorem step74583 : Forces 13 101 10 [1,0,0,3,0,4,0,5,0,7,6,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step210748 : Forces 13 101 12 [1,9,0,3,0,4,0,5,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step210749 : Forces 13 101 12 [1,9,11,3,0,4,0,5,0,7,6,2] [] Required := by
  refine priced 10001 [(1429,p 0xb94941120e61a3148),(1428,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step210750 : Forces 13 101 12 [1,9,0,3,11,4,0,5,0,7,6,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step210751 : Forces 13 101 12 [1,9,0,3,0,4,11,5,0,7,6,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step210752 : Forces 13 101 12 [1,9,0,3,0,4,0,5,11,7,6,2] [] Required := by
  refine priced 49 [(1,p 0x1524e622414834618830c2),(2,p 0x1324e61e394834418820c2),(1,p 0x1324e61e39482c418820c2),(2,p 0x1324e61e31482c418820c2)] ?_
  decide +kernel

theorem step134468 : Forces 13 101 11 [1,9,0,3,0,4,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step210748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210749⟩, True.intro⟩, step210750⟩, True.intro⟩, step210751⟩, True.intro⟩, step210752⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74584 : Forces 13 101 10 [1,9,0,3,0,4,0,5,0,7,6,2] [] Required := by
  refine advance 0 2 ?_ step134468
  decide +kernel

theorem step74585 : Forces 13 101 10 [1,0,9,3,0,4,0,5,0,7,6,2] [] Required := by
  refine priced 10001 [(149,p 0xc98941928e62241481ca31a3082),(523,p 0xc98941324e61e394818a3122082),(895,p 0x5494a0890730d18a4122082)] ?_
  decide +kernel

theorem step74586 : Forces 13 101 10 [1,0,0,3,9,4,0,5,0,7,6,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step74587 : Forces 13 101 10 [1,0,0,3,0,4,9,5,0,7,6,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step74588 : Forces 13 101 10 [1,0,0,3,0,4,0,5,9,7,6,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step34934 : Forces 13 101 9 [1,0,0,3,0,4,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step74583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step74584⟩, step74585⟩, True.intro⟩, step74586⟩, True.intro⟩, step74587⟩, True.intro⟩, step74588⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15552 : Forces 13 101 8 [1,0,0,3,0,4,0,5,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step34934
  decide +kernel

theorem step7139 : Forces 13 101 7 [1,0,0,3,0,4,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step15546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step15547⟩, step15548⟩, True.intro⟩, step15549⟩, True.intro⟩, step15550⟩, True.intro⟩, step15551⟩, step15552⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2866 : Forces 13 101 6 [1,0,0,3,0,4,0,5,0,0,0,2] [] Required := by
  refine splitGap ?_ step7132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step7133⟩, step7134⟩, True.intro⟩, step7135⟩, True.intro⟩, step7136⟩, True.intro⟩, step7137⟩, step7138⟩, step7139⟩, True.intro⟩
  decide +kernel

end Pure13L101
