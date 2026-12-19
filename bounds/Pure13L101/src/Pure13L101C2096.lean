import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step3655 : Forces 13 101 6 [2,0,0,1,0,4,0,0,0,0,0,3] [5] Required := by
  refine priced 18 [(1,p 0x32cb2ca649cc4472905962882),(1,p 0x32cb29a641cc3c62904922082),(1,p 0x32ca69a239cc34529038e1882)] ?_
  decide +kernel

theorem step9464 : Forces 13 101 7 [2,5,0,1,0,4,0,0,0,0,0,3] [6] Required := by
  refine priced 18 [(1,p 0x1965965324e62239482c518828c2),(1,p 0x196594d320e61e314824418820c2),(1,p 0x196534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step9465 : Forces 13 101 7 [2,5,6,1,0,4,0,0,0,0,0,3] [] Required := by
  refine collision 0 2 2 4 7 ?_
  decide +kernel

theorem step9466 : Forces 13 101 7 [2,5,0,1,6,4,0,0,0,0,0,3] [] Required := by
  refine collision 0 2 3 5 7 ?_
  decide +kernel

theorem step9467 : Forces 13 101 7 [2,5,0,1,0,4,6,0,0,0,0,3] [] Required := by
  refine priced 10000 [(476,p 0xcb2caa4a0e25062241482c418820c2),(159,p 0xcb2ca64a0e21061e394824418820c2),(794,p 0xcb2ca64a0e21061e314824418820c2),(158,p 0xcb2aa6420e21061e314824418820c2),(318,p 0x64a5284210)] ?_
  decide +kernel

theorem step9468 : Forces 13 101 7 [2,5,0,1,0,4,0,6,0,0,0,3] [] Required := by
  refine priced 10000 [(333,p 0xcb2c98941528e622414834618830c2),(267,p 0xcb2c98941528e622414834518820c2),(200,p 0xcb2c94941324e61a314824418820c2),(400,p 0xcb2a92941120e61a314824418820c2),(400,p 0x2e5294),(2000,p 0x5ad6)] ?_
  decide +kernel

theorem step9469 : Forces 13 101 7 [2,5,0,1,0,4,0,0,6,0,0,3] [] Required := by
  refine priced 9996 [(588,p 0xcb262925d524e61e39482c518828c2),(588,p 0xcb262925d324e61e39482c518820c2),(589,p 0x5ad6)] ?_
  decide +kernel

theorem step9470 : Forces 13 101 7 [2,5,0,1,0,4,0,0,0,6,0,3] [] Required := by
  refine priced 10001 [(117,p 0xc98b51965728e622414834618830c2),(526,p 0xc98b51955320e61e39482c418820c2),(117,p 0xc98b51955320e61e394824418820c2),(527,p 0xc98b51955120e61e394824418820c2),(58,p 0xc98b51755120e61e394824418820c2),(59,p 0xc98b51755120e61a314824418820c2),(58,p 0xc98b5174d120e61a314824418820c2),(1053,p 0xb5ac4210)] ?_
  decide +kernel

theorem step48118 : Forces 13 101 9 [2,5,0,1,0,4,0,0,0,0,6,3] [8] Required := by
  refine priced 18 [(1,p 0x65965324e62239482c518828c2),(1,p 0x6594d320e61e314824418820c2),(1,p 0x6534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step48119 : Forces 13 101 9 [2,5,8,1,0,4,0,0,0,0,6,3] [] Required := by
  refine collision 2 4 10 12 9 ?_
  decide +kernel

theorem step48120 : Forces 13 101 9 [2,5,0,1,8,4,0,0,0,0,6,3] [] Required := by
  refine collision 3 5 10 12 9 ?_
  decide +kernel

theorem step48121 : Forces 13 101 9 [2,5,0,1,0,4,8,0,0,0,6,3] [] Required := by
  refine priced 25 [(1,p 0x32caa4a0e25061e39482c418820c2),(2,p 0x32caa4a0e21061e394824418820c2),(1,p 0x32aa6420e21061e394824418820c2),(2,p 0x4210)] ?_
  decide +kernel

theorem step164355 : Forces 13 101 11 [2,5,0,1,0,4,0,8,0,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step164356 : Forces 13 101 11 [2,5,10,1,0,4,0,8,0,0,6,3] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step164357 : Forces 13 101 11 [2,5,0,1,10,4,0,8,0,0,6,3] [] Required := by
  refine priced 10000 [(455,p 0x1964c4a0b92730839441c834618828c2),(454,p 0x1964c4a0992730839441c834618828c2)] ?_
  decide +kernel

theorem step251404 : Forces 13 101 12 [2,5,0,1,0,4,10,8,0,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step251405 : Forces 13 101 12 [2,5,11,1,0,4,10,8,0,0,6,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step251406 : Forces 13 101 12 [2,5,0,1,11,4,10,8,0,0,6,3] [] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step251407 : Forces 13 101 12 [2,5,0,1,0,4,10,8,11,0,6,3] [] Required := by
  refine priced 25 [(1,p 0x32629229481e39482c418820c2),(2,p 0x32629229481e394824418820c2),(1,p 0x1929491e394824418820c2)] ?_
  decide +kernel

theorem step347955 : Forces 13 101 13 [2,5,0,1,0,4,10,8,0,11,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step347956 : Forces 13 101 13 [2,5,12,1,0,4,10,8,0,11,6,3] [] Required := by
  refine collision 0 4 9 12 20 ?_
  decide +kernel

theorem step347957 : Forces 13 101 13 [2,5,0,1,12,4,10,8,0,11,6,3] [] Required := by
  refine collision 3 6 9 11 17 ?_
  decide +kernel

theorem step347958 : Forces 13 101 13 [2,5,0,1,0,4,10,8,12,11,6,3] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step251408 : Forces 13 101 12 [2,5,0,1,0,4,10,8,0,11,6,3] [] Required := by
  refine splitGap ?_ step347955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347956⟩, True.intro⟩, step347957⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347958⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164358 : Forces 13 101 11 [2,5,0,1,0,4,10,8,0,0,6,3] [] Required := by
  refine splitGap ?_ step251404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251405⟩, True.intro⟩, step251406⟩, True.intro⟩, True.intro⟩, True.intro⟩, step251407⟩, step251408⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164359 : Forces 13 101 11 [2,5,0,1,0,4,0,8,10,0,6,3] [] Required := by
  refine priced 5000 [(128,p 0x19314918a41524e622414834618830c2),(385,p 0x19314916a41324e61e39482c418820c2),(128,p 0xc96a49120e61a314824418820c2)] ?_
  decide +kernel

theorem step251409 : Forces 13 101 12 [2,5,0,1,0,4,0,8,0,10,6,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step251410 : Forces 13 101 12 [2,5,11,1,0,4,0,8,0,10,6,3] [] Required := by
  refine collision 0 4 9 12 19 ?_
  decide +kernel

theorem step251411 : Forces 13 101 12 [2,5,0,1,11,4,0,8,0,10,6,3] [] Required := by
  refine collision 3 6 9 11 16 ?_
  decide +kernel

theorem step251412 : Forces 13 101 12 [2,5,0,1,0,4,11,8,0,10,6,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step251413 : Forces 13 101 12 [2,5,0,1,0,4,0,8,11,10,6,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step164360 : Forces 13 101 11 [2,5,0,1,0,4,0,8,0,10,6,3] [] Required := by
  refine splitGap ?_ step251409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251410⟩, True.intro⟩, step251411⟩, True.intro⟩, step251412⟩, True.intro⟩, step251413⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98415 : Forces 13 101 10 [2,5,0,1,0,4,0,8,0,0,6,3] [] Required := by
  refine splitGap ?_ step164355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164356⟩, True.intro⟩, step164357⟩, True.intro⟩, step164358⟩, True.intro⟩, step164359⟩, step164360⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48122 : Forces 13 101 9 [2,5,0,1,0,4,0,8,0,0,6,3] [] Required := by
  refine advance 10 12 ?_ step98415
  decide +kernel

theorem step48123 : Forces 13 101 9 [2,5,0,1,0,4,0,0,8,0,6,3] [] Required := by
  refine priced 8 [(1,p 0x3262925d324e61e39482c518820c2)] ?_
  decide +kernel

theorem step48124 : Forces 13 101 9 [2,5,0,1,0,4,0,0,0,8,6,3] [] Required := by
  refine priced 10002 [(278,p 0x1965524e622414834618830c2),(833,p 0x1955320e61e394824418820c2),(278,p 0x174d120e61a314824418820c2),(555,p 0x4210)] ?_
  decide +kernel

theorem step21031 : Forces 13 101 8 [2,5,0,1,0,4,0,0,0,0,6,3] [] Required := by
  refine splitGap ?_ step48118 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48119⟩, True.intro⟩, step48120⟩, True.intro⟩, step48121⟩, step48122⟩, step48123⟩, step48124⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9471 : Forces 13 101 7 [2,5,0,1,0,4,0,0,0,0,6,3] [] Required := by
  refine advance 0 2 ?_ step21031
  decide +kernel

theorem step3656 : Forces 13 101 6 [2,5,0,1,0,4,0,0,0,0,0,3] [] Required := by
  refine splitGap ?_ step9464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9465⟩, True.intro⟩, step9466⟩, True.intro⟩, step9467⟩, step9468⟩, step9469⟩, step9470⟩, step9471⟩, True.intro⟩
  decide +kernel

theorem step3657 : Forces 13 101 6 [2,0,5,1,0,4,0,0,0,0,0,3] [] Required := by
  refine priced 10003 [(198,p 0x196596592ce622414820a31a3082),(39,p 0x1965965724e61e39481ca3162882),(237,p 0x196595d520e61e314818a3162882),(40,p 0x196595d320e61e314818a3122082),(277,p 0x196594d320e61e314814a3122082),(39,p 0x196594d320e61a314814a3122082),(296,p 0x196554d120e61a294814a3122082),(317,p 0xcb2aa6890730d14a4122082)] ?_
  decide +kernel

theorem step3658 : Forces 13 101 6 [2,0,0,1,5,4,0,0,0,0,0,3] [] Required := by
  refine priced 10000 [(833,p 0x1965965324e610728839069a3082),(417,p 0x6594d13c739839ca1ce40a1082),(417,p 0x1965321080a1082)] ?_
  decide +kernel

theorem step3659 : Forces 13 101 6 [2,0,0,1,0,4,5,0,0,0,0,3] [] Required := by
  refine priced 10002 [(714,p 0x1965954941c4a0c4472905922082),(715,p 0x196594c941c420c3c72904922082),(714,p 0xc94a50842038a1082)] ?_
  decide +kernel

theorem step3660 : Forces 13 101 6 [2,0,0,1,0,4,0,5,0,0,0,3] [] Required := by
  refine priced 10004 [(97,p 0x1965931282e51cc44829069a3082),(388,p 0x1965931282e51cc44829069a2882),(98,p 0x1965931282a49cc44829069a2882),(145,p 0x196592d282649cc3462904922082),(437,p 0x1965525282241cc3462904922082),(291,p 0x19294a0a1082),(583,p 0xb5ac1084)] ?_
  decide +kernel

theorem step3661 : Forces 13 101 6 [2,0,0,1,0,4,0,0,5,0,0,3] [] Required := by
  refine priced 10001 [(417,p 0x1964c524ca649cc3c72906962882),(416,p 0x1964c524ba649cc3c72905922082),(417,p 0x1964c524aa649cc3c72905922082),(417,p 0x316b0a1082),(416,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step3662 : Forces 13 101 6 [2,0,0,1,0,4,0,0,0,5,0,3] [] Required := by
  refine priced 10001 [(59,p 0x19316a32caa51cc44829069a3082),(119,p 0x19316a32caa51cc4482906962082),(59,p 0x19316a32caa49cc4482906962082),(236,p 0x19316a32ba641cc3c72905922082),(770,p 0x19316a32aa241cc3c72904922082),(236,p 0x19316a2a9a241cc3462904922082),(355,p 0x62d621080a1082),(178,p 0xb5ac4210)] ?_
  decide +kernel

theorem step9472 : Forces 13 101 7 [2,0,0,1,0,4,0,0,0,0,5,3] [6] Required := by
  refine priced 18 [(1,p 0xcb2ca649cc4472905962882),(1,p 0xcb29a641cc3c62904922082),(1,p 0xca69a239cc34529038e1882)] ?_
  decide +kernel

theorem step9473 : Forces 13 101 7 [2,6,0,1,0,4,0,0,0,0,5,3] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step9474 : Forces 13 101 7 [2,0,6,1,0,4,0,0,0,0,5,3] [] Required := by
  refine priced 10003 [(198,p 0x6596592ce622414820a31a3082),(39,p 0x65965724e61e39481ca3162882),(237,p 0x6595d520e61e314818a3162882),(40,p 0x6595d320e61e314818a3122082),(277,p 0x6594d320e61e314814a3122082),(39,p 0x6594d320e61a314814a3122082),(296,p 0x6554d120e61a294814a3122082),(317,p 0x32aa6890730d14a4122082)] ?_
  decide +kernel

theorem step9475 : Forces 13 101 7 [2,0,0,1,6,4,0,0,0,0,5,3] [] Required := by
  refine priced 10002 [(208,p 0x6596572ce610728839069a3082),(209,p 0x65965324e610728839069a3082),(833,p 0x32ca699073073944922082),(139,p 0x629421080a1082),(278,p 0x21080a1082)] ?_
  decide +kernel

theorem step9476 : Forces 13 101 7 [2,0,0,1,0,4,6,0,0,0,5,3] [] Required := by
  refine priced 10001 [(345,p 0x65964c41c5a0c44829079a3082),(230,p 0x6594c941c420c3c72904922082),(459,p 0x6594c941c420c3c62904922082),(230,p 0x6554c841c420c3c62904922082),(58,p 0x16a51121070a1082)] ?_
  decide +kernel

theorem step9477 : Forces 13 101 7 [2,0,0,1,0,4,0,6,0,0,5,3] [] Required := by
  refine priced 10002 [(532,p 0x65931282a49cc4482906962882),(106,p 0x65931282a49cc4482906922082),(213,p 0x65729282641cc3462904922082),(213,p 0x65729282241cc3462904922082),(213,p 0x65525282241cc3462904922082),(212,p 0x52941ce70a1082)] ?_
  decide +kernel

theorem step9478 : Forces 13 101 7 [2,0,0,1,0,4,0,0,6,0,5,3] [] Required := by
  refine priced 10000 [(303,p 0x64c524cae51cc44829069a3082),(76,p 0x64c524ca649cc3c729069a3082),(227,p 0x64c524ca649cc3c72906922082),(606,p 0x64c5249a641cc3c62904922082)] ?_
  decide +kernel

theorem step9479 : Forces 13 101 7 [2,0,0,1,0,4,0,0,0,6,5,3] [] Required := by
  refine priced 20 [(1,p 0x32ba641cc3c72905922082),(1,p 0x32aa241cc3c72905922082),(1,p 0x32aa241cc3c72904922082),(1,p 0x111ce70a1082)] ?_
  decide +kernel

theorem step3663 : Forces 13 101 6 [2,0,0,1,0,4,0,0,0,0,5,3] [] Required := by
  refine splitGap ?_ step9472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step9473⟩, step9474⟩, True.intro⟩, step9475⟩, True.intro⟩, step9476⟩, step9477⟩, step9478⟩, step9479⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1206 : Forces 13 101 5 [2,0,0,1,0,4,0,0,0,0,0,3] [] Required := by
  refine splitGap ?_ step3655 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step3656⟩, step3657⟩, True.intro⟩, step3658⟩, True.intro⟩, step3659⟩, step3660⟩, step3661⟩, step3662⟩, step3663⟩, True.intro⟩
  decide +kernel

theorem step3664 : Forces 13 101 6 [2,0,0,1,0,0,4,0,0,0,0,3] [5] Required := by
  refine priced 18 [(1,p 0x32cb2c9283934472905962882),(1,p 0x32cb299283913c62904922082),(1,p 0x32ca6990838f34529038e1882)] ?_
  decide +kernel

theorem step9480 : Forces 13 101 7 [2,5,0,1,0,0,4,0,0,0,0,3] [6] Required := by
  refine priced 18 [(1,p 0x1965964941c9a239482c518828c2),(1,p 0x196594c941c89e314824418820c2),(1,p 0x196534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step9481 : Forces 13 101 7 [2,5,6,1,0,0,4,0,0,0,0,3] [] Required := by
  refine collision 0 2 2 4 7 ?_
  decide +kernel

theorem step9482 : Forces 13 101 7 [2,5,0,1,6,0,4,0,0,0,0,3] [] Required := by
  refine collision 0 2 3 5 7 ?_
  decide +kernel

theorem step9483 : Forces 13 101 7 [2,5,0,1,0,6,4,0,0,0,0,3] [] Required := by
  refine priced 10000 [(476,p 0xcb2caa4a0e25062241482c418820c2),(159,p 0xcb2ca64a0e21061e394824418820c2),(794,p 0xcb2ca64a0e21061e314824418820c2),(158,p 0xcb2aa6420e21061e314824418820c2),(318,p 0x64a5284210)] ?_
  decide +kernel

theorem step9484 : Forces 13 101 7 [2,5,0,1,0,0,4,6,0,0,0,3] [] Required := by
  refine priced 10004 [(323,p 0xcb2c98940c49caa2414844718838c2),(322,p 0xcb2c98940c49c9a241482c518828c2),(323,p 0xcb2a92940949c896294824418820c2),(645,p 0x325294),(968,p 0x5ad6)] ?_
  decide +kernel

theorem step9485 : Forces 13 101 7 [2,5,0,1,0,0,4,0,6,0,0,3] [] Required := by
  refine priced 9997 [(588,p 0xcb262925ca41c99e39482c518828c2),(588,p 0xcb262925c941c99e39482c518820c2),(589,p 0xb5ac318c)] ?_
  decide +kernel

theorem step9486 : Forces 13 101 7 [2,5,0,1,0,0,4,0,0,6,0,3] [] Required := by
  refine priced 10001 [(233,p 0xc98b51954a41c8a241482c518828c2),(930,p 0xc98b51954a41c89e39482c418820c2),(232,p 0xc98b5154c841c89a314824418820c2),(233,p 0x16b588420318c),(232,p 0xb5ac4210),(1628,p 0x5ad6)] ?_
  decide +kernel

theorem step48125 : Forces 13 101 9 [2,5,0,1,0,0,4,0,0,0,6,3] [8] Required := by
  refine priced 18 [(1,p 0x65964941c9a239482c518828c2),(1,p 0x6594c941c89e314824418820c2),(1,p 0x6534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step48126 : Forces 13 101 9 [2,5,8,1,0,0,4,0,0,0,6,3] [] Required := by
  refine collision 2 4 10 12 9 ?_
  decide +kernel

theorem step48127 : Forces 13 101 9 [2,5,0,1,8,0,4,0,0,0,6,3] [] Required := by
  refine collision 3 5 10 12 9 ?_
  decide +kernel

theorem step48128 : Forces 13 101 9 [2,5,0,1,0,8,4,0,0,0,6,3] [] Required := by
  refine priced 25 [(1,p 0x32caa4a0e25061e39482c418820c2),(2,p 0x32caa4a0e21061e394824418820c2),(1,p 0x32aa6420e21061e394824418820c2),(2,p 0x4210)] ?_
  decide +kernel

theorem step164361 : Forces 13 101 11 [2,5,0,1,0,0,4,8,0,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step164362 : Forces 13 101 11 [2,5,10,1,0,0,4,8,0,0,6,3] [] Required := by
  refine priced 10 [(1,p 0x65925281293913c52902946),(1,p 0x65525281293913c52902946)] ?_
  decide +kernel

theorem step164363 : Forces 13 101 11 [2,5,0,1,10,0,4,8,0,0,6,3] [] Required := by
  refine priced 10001 [(536,p 0x1964c4a05a4e4c8314418834618828c2),(357,p 0x1964c4a04a4e44831439882c518828c2),(178,p 0x653252822318a24418818c2)] ?_
  decide +kernel

theorem step164364 : Forces 13 101 11 [2,5,0,1,0,10,4,8,0,0,6,3] [] Required := by
  refine priced 16 [(1,p 0x1964c4a05a4e252622414834518828c2),(1,p 0xcaa4a5025271a314824418820c2)] ?_
  decide +kernel

theorem step164365 : Forces 13 101 11 [2,5,0,1,0,0,4,8,10,0,6,3] [] Required := by
  refine priced 9999 [(833,p 0x19314918a40a51c9a239482c518828c2),(417,p 0x64a52489e294824418820c2)] ?_
  decide +kernel

theorem step251414 : Forces 13 101 12 [2,5,0,1,0,0,4,8,0,10,6,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step251415 : Forces 13 101 12 [2,5,11,1,0,0,4,8,0,10,6,3] [] Required := by
  refine collision 0 4 9 12 19 ?_
  decide +kernel

theorem step251416 : Forces 13 101 12 [2,5,0,1,11,0,4,8,0,10,6,3] [] Required := by
  refine collision 3 5 6 8 12 ?_
  decide +kernel

theorem step403270 : Forces 13 101 14 [2,5,0,1,0,11,4,8,0,10,6,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step403271 : Forces 13 101 14 [2,5,13,1,0,11,4,8,0,10,6,3] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step403272 : Forces 13 101 14 [2,5,0,1,13,11,4,8,0,10,6,3] [] Required := by
  refine priced 10003 [(455,p 0xc98940a49c4a4c2c518828c2),(227,p 0x64a4a04a4e2c518820c2),(227,p 0x64a4a04a4e24418820c2),(455,p 0x2e4a5024418820c2)] ?_
  decide +kernel

theorem step403273 : Forces 13 101 14 [2,5,0,1,0,11,4,8,13,10,6,3] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step347959 : Forces 13 101 13 [2,5,0,1,0,11,4,8,0,10,6,3] [] Required := by
  refine splitGap ?_ step403270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403271⟩, True.intro⟩, step403272⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403273⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251417 : Forces 13 101 12 [2,5,0,1,0,11,4,8,0,10,6,3] [] Required := by
  refine advance 6 8 ?_ step347959
  decide +kernel

theorem step251418 : Forces 13 101 12 [2,5,0,1,0,0,4,8,11,10,6,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step164366 : Forces 13 101 11 [2,5,0,1,0,0,4,8,0,10,6,3] [] Required := by
  refine splitGap ?_ step251414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251415⟩, True.intro⟩, step251416⟩, step251417⟩, True.intro⟩, True.intro⟩, step251418⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98416 : Forces 13 101 10 [2,5,0,1,0,0,4,8,0,0,6,3] [] Required := by
  refine splitGap ?_ step164361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164362⟩, True.intro⟩, step164363⟩, step164364⟩, True.intro⟩, True.intro⟩, step164365⟩, step164366⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48129 : Forces 13 101 9 [2,5,0,1,0,0,4,8,0,0,6,3] [] Required := by
  refine advance 10 12 ?_ step98416
  decide +kernel

theorem step48130 : Forces 13 101 9 [2,5,0,1,0,0,4,0,8,0,6,3] [] Required := by
  refine priced 8 [(1,p 0x32629254a41c99e39482c518820c2)] ?_
  decide +kernel

theorem step48131 : Forces 13 101 9 [2,5,0,1,0,0,4,0,0,8,6,3] [] Required := by
  refine priced 10003 [(1429,p 0x1954941c89e39482c418820c2),(1428,p 0x4210)] ?_
  decide +kernel

theorem step21032 : Forces 13 101 8 [2,5,0,1,0,0,4,0,0,0,6,3] [] Required := by
  refine splitGap ?_ step48125 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48126⟩, True.intro⟩, step48127⟩, step48128⟩, True.intro⟩, step48129⟩, step48130⟩, step48131⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9487 : Forces 13 101 7 [2,5,0,1,0,0,4,0,0,0,6,3] [] Required := by
  refine advance 0 2 ?_ step21032
  decide +kernel

theorem step3665 : Forces 13 101 6 [2,5,0,1,0,0,4,0,0,0,0,3] [] Required := by
  refine splitGap ?_ step9480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9481⟩, True.intro⟩, step9482⟩, step9483⟩, True.intro⟩, step9484⟩, step9485⟩, step9486⟩, step9487⟩, True.intro⟩
  decide +kernel

theorem step3666 : Forces 13 101 6 [2,0,5,1,0,0,4,0,0,0,0,3] [] Required := by
  refine priced 10000 [(263,p 0x1965964c41c9a241481ca3162882),(848,p 0x196594c941c89e314814a3122082),(29,p 0x196554c941c89e314814a3122082),(117,p 0x196554c941c89a294814a3122082),(176,p 0x196554c941c896294814a3122082),(29,p 0x196554c841c896294814a3122082),(117,p 0xcb29a2420e44b14a4122082)] ?_
  decide +kernel

theorem step3667 : Forces 13 101 6 [2,0,0,1,5,0,4,0,0,0,0,3] [] Required := by
  refine priced 10002 [(105,p 0x1965964b41c99062883106962882),(316,p 0x196595ca41c89062883106962882),(316,p 0x196595ca41c89062883105962882),(316,p 0x1965954941c89062873105962882),(52,p 0x1965544841c78e628731048a1082),(737,p 0x65525290a1082)] ?_
  decide +kernel

theorem step3668 : Forces 13 101 6 [2,0,0,1,0,5,4,0,0,0,0,3] [] Required := by
  refine priced 10002 [(714,p 0x1965954941c4a0c4472905922082),(715,p 0x196594c941c420c3c72904922082),(714,p 0xc94a50842038a1082)] ?_
  decide +kernel

theorem step3669 : Forces 13 101 6 [2,0,0,1,0,0,4,5,0,0,0,3] [] Required := by
  refine priced 9998 [(102,p 0x1965931281893934482906962882),(612,p 0x1965931281693934482906962882),(408,p 0x1965325281293913452904922082),(102,p 0x32c9294912c529048e1882),(205,p 0x32529418c60a1082),(306,p 0x19294a0a1082),(204,p 0x316b0a1082)] ?_
  decide +kernel

theorem step3670 : Forces 13 101 6 [2,0,0,1,0,0,4,0,5,0,0,3] [] Required := by
  refine priced 10001 [(417,p 0x1964c524c9483933c72905962882),(208,p 0x1964c524a9283933c72905962882),(625,p 0x1964c524a9283933c72905922082),(625,p 0x316b0a1082)] ?_
  decide +kernel

theorem step3671 : Forces 13 101 6 [2,0,0,1,0,0,4,0,0,5,0,3] [] Required := by
  refine priced 16 [(2,p 0x19316a32a9483913c72905922082),(1,p 0x64c5a8890838f2c529048a1082)] ?_
  decide +kernel

theorem step9488 : Forces 13 101 7 [2,0,0,1,0,0,4,0,0,0,5,3] [6] Required := by
  refine priced 18 [(1,p 0xcb2c9283934472905962882),(1,p 0xcb299283913c62904922082),(1,p 0xca6990838f34529038e1882)] ?_
  decide +kernel

theorem step9489 : Forces 13 101 7 [2,6,0,1,0,0,4,0,0,0,5,3] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step9490 : Forces 13 101 7 [2,0,6,1,0,0,4,0,0,0,5,3] [] Required := by
  refine priced 10000 [(263,p 0x65964c41c9a241481ca3162882),(526,p 0x6594c941c89e314814a3122082),(395,p 0x6574c941c89e314814a3122082),(132,p 0x6574c941c89a294814a3122082),(263,p 0x32aa6420e44b14a4122082)] ?_
  decide +kernel

theorem step9491 : Forces 13 101 7 [2,0,0,1,6,0,4,0,0,0,5,3] [] Required := by
  refine priced 10004 [(135,p 0x65964c41ca92628931079e3882),(358,p 0x65964c41c99062883107962882),(449,p 0x65954941c88e62873105962882),(807,p 0x294a0a1082)] ?_
  decide +kernel

theorem step9492 : Forces 13 101 7 [2,0,0,1,0,6,4,0,0,0,5,3] [] Required := by
  refine priced 10007 [(202,p 0x65964c41c620c4c929089e3882),(75,p 0x6594c941c420c3c72905922082),(932,p 0x6594c941c420c3c62904922082),(76,p 0x6554c841c420c3c62904922082),(100,p 0x65344841c420c34629048a1082),(328,p 0x529421080a1082)] ?_
  decide +kernel

theorem step9493 : Forces 13 101 7 [2,0,0,1,0,0,4,6,0,0,5,3] [] Required := by
  refine priced 10003 [(667,p 0x65931281893934482907962882),(666,p 0x3299294112c529048e1882),(1000,p 0xa1082)] ?_
  decide +kernel

theorem step9494 : Forces 13 101 7 [2,0,0,1,0,0,4,0,6,0,5,3] [] Required := by
  refine priced 10000 [(250,p 0x64c524c9883933c72905962882),(583,p 0x64c524a9283933c72905962882),(417,p 0x64c524a9283933c72904922082)] ?_
  decide +kernel

theorem step9495 : Forces 13 101 7 [2,0,0,1,0,0,4,0,0,6,5,3] [] Required := by
  refine priced 10003 [(1429,p 0x32a9283913c72905922082),(714,p 0x1121070a1082)] ?_
  decide +kernel

theorem step3672 : Forces 13 101 6 [2,0,0,1,0,0,4,0,0,0,5,3] [] Required := by
  refine splitGap ?_ step9488 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step9489⟩, step9490⟩, True.intro⟩, step9491⟩, step9492⟩, True.intro⟩, step9493⟩, step9494⟩, step9495⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1207 : Forces 13 101 5 [2,0,0,1,0,0,4,0,0,0,0,3] [] Required := by
  refine splitGap ?_ step3664 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step3665⟩, step3666⟩, True.intro⟩, step3667⟩, step3668⟩, True.intro⟩, step3669⟩, step3670⟩, step3671⟩, step3672⟩, True.intro⟩
  decide +kernel

theorem step1208 : Forces 13 101 5 [2,0,0,1,0,0,0,4,0,0,0,3] [] Required := by
  refine priced 9998 [(408,p 0x32cb262505d34482906962882),(204,p 0x32cb262505534482906962882),(204,p 0x32cb25a504d13462905922082),(408,p 0x32caa4a504513462904922082),(205,p 0xc94a50f18c60a1082),(1020,p 0xb5ac1084)] ?_
  decide +kernel

theorem step1209 : Forces 13 101 5 [2,0,0,1,0,0,0,0,4,0,0,3] [] Required := by
  refine priced 10000 [(303,p 0x32c98a4995533c72906962882),(152,p 0x32c98a4994d33c72905962882),(151,p 0x32c98a4974d33c72905962882),(152,p 0x32c98a4974d33c72905922082),(454,p 0x32c98a4954d33c72905922082),(758,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step1210 : Forces 13 101 5 [2,0,0,1,0,0,0,0,0,4,0,3] [] Required := by
  refine priced 10001 [(96,p 0x3262d46595514482906962882),(192,p 0x3262d46595514482905962882),(97,p 0x3262d46595513c72905962882),(673,p 0x3262d46554d13c72905922082),(288,p 0x3262d45d54513462904922082),(481,p 0x325ad444f18c60a1082)] ?_
  decide +kernel

theorem step3673 : Forces 13 101 6 [2,0,0,1,0,0,0,0,0,0,4,3] [5] Required := by
  refine priced 18 [(1,p 0x196594d34472905962882),(1,p 0x196534d13c62904922082),(1,p 0x194d344f34529038e1882)] ?_
  decide +kernel

theorem step3674 : Forces 13 101 6 [2,5,0,1,0,0,0,0,0,0,4,3] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step3675 : Forces 13 101 6 [2,0,5,1,0,0,0,0,0,0,4,3] [] Required := by
  refine priced 10002 [(333,p 0xcb2caa9a239481ca3162882),(223,p 0xcb2aa689e314818a3122082),(222,p 0xcb29a689a314818a3122082),(444,p 0xcb29a689a294814a3122082),(111,p 0xcaa9a289a294814a3122082),(223,p 0xca69a289a294814a3122082),(333,p 0x89e318c)] ?_
  decide +kernel

theorem step3676 : Forces 13 101 6 [2,0,0,1,5,0,0,0,0,0,4,3] [] Required := by
  refine priced 9998 [(441,p 0xcb2caa89062883106962882),(294,p 0xcb2ca689062873106962882),(294,p 0xcb2aa689062873105962882),(442,p 0x5d344f18c60a1082),(147,p 0x12948f18c60a1082),(294,p 0x4a521ce70a1082)] ?_
  decide +kernel

end Pure13L101
