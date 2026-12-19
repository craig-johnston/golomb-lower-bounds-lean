import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step3691 : Forces 13 101 6 [3,0,0,1,0,4,0,0,0,0,0,2] [5] Required := by
  refine priced 18 [(1,p 0x32cb2ca649cc4472905962882),(1,p 0x32cb29a641cc3c62904922082),(1,p 0x32ca69a239cc34529038e1882)] ?_
  decide +kernel

theorem step9552 : Forces 13 101 7 [3,5,0,1,0,4,0,0,0,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x1965965324e62239482c518828c2),(1,p 0x196594d320e61e314824418820c2),(1,p 0x196534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step9553 : Forces 13 101 7 [3,5,6,1,0,4,0,0,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0xcb2cb299273111ca40a51852882942),(1,p 0x196594d320e61e3148),(1,p 0x196534d11ce61a2948)] ?_
  decide +kernel

theorem step9554 : Forces 13 101 7 [3,5,0,1,6,4,0,0,0,0,0,2] [] Required := by
  refine priced 10002 [(667,p 0xcb2cb2a92730939439c834618830c2),(666,p 0x65955344739839ca1c318818c2),(667,p 0x325294)] ?_
  decide +kernel

theorem step9555 : Forces 13 101 7 [3,5,0,1,0,4,6,0,0,0,0,2] [] Required := by
  refine priced 10000 [(476,p 0xcb2caa4a0e25062241482c418820c2),(159,p 0xcb2ca64a0e21061e394824418820c2),(794,p 0xcb2ca64a0e21061e314824418820c2),(158,p 0xcb2aa6420e21061e314824418820c2),(318,p 0x64a5284210)] ?_
  decide +kernel

theorem step9556 : Forces 13 101 7 [3,5,0,1,0,4,0,6,0,0,0,2] [] Required := by
  refine priced 10000 [(333,p 0xcb2c98941528e622414834618830c2),(267,p 0xcb2c98941528e622414834518820c2),(200,p 0xcb2c94941324e61a314824418820c2),(400,p 0xcb2a92941120e61a314824418820c2),(400,p 0x2e5294),(2000,p 0x5ad6)] ?_
  decide +kernel

theorem step9557 : Forces 13 101 7 [3,5,0,1,0,4,0,0,6,0,0,2] [] Required := by
  refine priced 9996 [(588,p 0xcb262925d524e61e39482c518828c2),(588,p 0xcb262925d324e61e39482c518820c2),(589,p 0x5ad6)] ?_
  decide +kernel

theorem step9558 : Forces 13 101 7 [3,5,0,1,0,4,0,0,0,6,0,2] [] Required := by
  refine priced 10001 [(117,p 0xc98b51965728e622414834618830c2),(526,p 0xc98b51955320e61e39482c418820c2),(117,p 0xc98b51955320e61e394824418820c2),(527,p 0xc98b51955120e61e394824418820c2),(58,p 0xc98b51755120e61e394824418820c2),(59,p 0xc98b51755120e61a314824418820c2),(58,p 0xc98b5174d120e61a314824418820c2),(1053,p 0xb5ac4210)] ?_
  decide +kernel

theorem step9559 : Forces 13 101 7 [3,5,0,1,0,4,0,0,0,0,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step3692 : Forces 13 101 6 [3,5,0,1,0,4,0,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step9552 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9553⟩, True.intro⟩, step9554⟩, True.intro⟩, step9555⟩, step9556⟩, step9557⟩, step9558⟩, step9559⟩, True.intro⟩
  decide +kernel

theorem step3693 : Forces 13 101 6 [3,0,5,1,0,4,0,0,0,0,0,2] [] Required := by
  refine priced 10003 [(198,p 0x196596592ce622414820a31a3082),(39,p 0x1965965724e61e39481ca3162882),(237,p 0x196595d520e61e314818a3162882),(40,p 0x196595d320e61e314818a3122082),(277,p 0x196594d320e61e314814a3122082),(39,p 0x196594d320e61a314814a3122082),(296,p 0x196554d120e61a294814a3122082),(317,p 0xcb2aa6890730d14a4122082)] ?_
  decide +kernel

theorem step3694 : Forces 13 101 6 [3,0,0,1,5,4,0,0,0,0,0,2] [] Required := by
  refine priced 10000 [(833,p 0x1965965324e610728839069a3082),(417,p 0x6594d13c739839ca1ce40a1082),(417,p 0x1965321080a1082)] ?_
  decide +kernel

theorem step3695 : Forces 13 101 6 [3,0,0,1,0,4,5,0,0,0,0,2] [] Required := by
  refine priced 10002 [(714,p 0x1965954941c4a0c4472905922082),(715,p 0x196594c941c420c3c72904922082),(714,p 0xc94a50842038a1082)] ?_
  decide +kernel

theorem step3696 : Forces 13 101 6 [3,0,0,1,0,4,0,5,0,0,0,2] [] Required := by
  refine priced 10004 [(97,p 0x1965931282e51cc44829069a3082),(388,p 0x1965931282e51cc44829069a2882),(98,p 0x1965931282a49cc44829069a2882),(145,p 0x196592d282649cc3462904922082),(437,p 0x1965525282241cc3462904922082),(291,p 0x19294a0a1082),(583,p 0xb5ac1084)] ?_
  decide +kernel

theorem step3697 : Forces 13 101 6 [3,0,0,1,0,4,0,0,5,0,0,2] [] Required := by
  refine priced 10001 [(417,p 0x1964c524ca649cc3c72906962882),(416,p 0x1964c524ba649cc3c72905922082),(417,p 0x1964c524aa649cc3c72905922082),(417,p 0x316b0a1082),(416,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step3698 : Forces 13 101 6 [3,0,0,1,0,4,0,0,0,5,0,2] [] Required := by
  refine priced 10001 [(59,p 0x19316a32caa51cc44829069a3082),(119,p 0x19316a32caa51cc4482906962082),(59,p 0x19316a32caa49cc4482906962082),(236,p 0x19316a32ba641cc3c72905922082),(770,p 0x19316a32aa241cc3c72904922082),(236,p 0x19316a2a9a241cc3462904922082),(355,p 0x62d621080a1082),(178,p 0xb5ac4210)] ?_
  decide +kernel

theorem step9560 : Forces 13 101 7 [3,0,0,1,0,4,0,0,0,0,5,2] [6] Required := by
  refine priced 18 [(1,p 0xcb2ca649cc4472905962882),(1,p 0xcb29a641cc3c62904922082),(1,p 0xca69a239cc34529038e1882)] ?_
  decide +kernel

theorem step48138 : Forces 13 101 9 [3,6,0,1,0,4,0,0,0,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x65965324e62239482c518828c2),(1,p 0x6594d320e61e314824418820c2),(1,p 0x6534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step48139 : Forces 13 101 9 [3,6,8,1,0,4,0,0,0,0,5,2] [] Required := by
  refine collision 0 2 2 4 9 ?_
  decide +kernel

theorem step48140 : Forces 13 101 9 [3,6,0,1,8,4,0,0,0,0,5,2] [] Required := by
  refine collision 0 2 3 5 9 ?_
  decide +kernel

theorem step48141 : Forces 13 101 9 [3,6,0,1,0,4,8,0,0,0,5,2] [] Required := by
  refine priced 25 [(1,p 0x32caa4a0e25061e39482c418820c2),(2,p 0x32caa4a0e21061e394824418820c2),(1,p 0x32aa6420e21061e394824418820c2),(2,p 0x4210)] ?_
  decide +kernel

theorem step164475 : Forces 13 101 11 [3,6,0,1,0,4,0,8,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step164476 : Forces 13 101 11 [3,6,10,1,0,4,0,8,0,0,5,2] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step164477 : Forces 13 101 11 [3,6,0,1,10,4,0,8,0,0,5,2] [] Required := by
  refine priced 10000 [(455,p 0x1964c4a0b92730839441c834618828c2),(454,p 0x1964c4a0992730839441c834618828c2)] ?_
  decide +kernel

theorem step251559 : Forces 13 101 12 [3,6,0,1,0,4,10,8,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step251560 : Forces 13 101 12 [3,6,11,1,0,4,10,8,0,0,5,2] [] Required := by
  refine collision 1 4 6 8 18 ?_
  decide +kernel

theorem step251561 : Forces 13 101 12 [3,6,0,1,11,4,10,8,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step251562 : Forces 13 101 12 [3,6,0,1,0,4,10,8,11,0,5,2] [] Required := by
  refine priced 13 [(1,p 0x32629229481e39482c418820c2),(1,p 0x1931491e394824418820c2)] ?_
  decide +kernel

theorem step251563 : Forces 13 101 12 [3,6,0,1,0,4,10,8,0,11,5,2] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step164478 : Forces 13 101 11 [3,6,0,1,0,4,10,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step251559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251560⟩, True.intro⟩, step251561⟩, True.intro⟩, True.intro⟩, True.intro⟩, step251562⟩, step251563⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164479 : Forces 13 101 11 [3,6,0,1,0,4,0,8,10,0,5,2] [] Required := by
  refine priced 5000 [(128,p 0x19314918a41524e622414834618830c2),(385,p 0x19314916a41324e61e39482c418820c2),(128,p 0xc96a49120e61a314824418820c2)] ?_
  decide +kernel

theorem step251564 : Forces 13 101 12 [3,6,0,1,0,4,0,8,0,10,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step251565 : Forces 13 101 12 [3,6,11,1,0,4,0,8,0,10,5,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step251566 : Forces 13 101 12 [3,6,0,1,11,4,0,8,0,10,5,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step251567 : Forces 13 101 12 [3,6,0,1,0,4,11,8,0,10,5,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step251568 : Forces 13 101 12 [3,6,0,1,0,4,0,8,11,10,5,2] [] Required := by
  refine priced 10002 [(323,p 0x1524e622414834618828c2),(645,p 0x1324e61e39482c418820c2),(322,p 0x1120e61a314824418820c2)] ?_
  decide +kernel

theorem step164480 : Forces 13 101 11 [3,6,0,1,0,4,0,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step251564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251565⟩, True.intro⟩, step251566⟩, True.intro⟩, step251567⟩, True.intro⟩, step251568⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98459 : Forces 13 101 10 [3,6,0,1,0,4,0,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step164475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164476⟩, True.intro⟩, step164477⟩, True.intro⟩, step164478⟩, True.intro⟩, step164479⟩, step164480⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48142 : Forces 13 101 9 [3,6,0,1,0,4,0,8,0,0,5,2] [] Required := by
  refine advance 0 2 ?_ step98459
  decide +kernel

theorem step48143 : Forces 13 101 9 [3,6,0,1,0,4,0,0,8,0,5,2] [] Required := by
  refine priced 8 [(1,p 0x3262925d324e61e39482c518820c2)] ?_
  decide +kernel

theorem step48144 : Forces 13 101 9 [3,6,0,1,0,4,0,0,0,8,5,2] [] Required := by
  refine priced 10002 [(1667,p 0x1955120e61e394824418820c2),(1666,p 0x4210)] ?_
  decide +kernel

theorem step21039 : Forces 13 101 8 [3,6,0,1,0,4,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step48138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48139⟩, True.intro⟩, step48140⟩, True.intro⟩, step48141⟩, step48142⟩, step48143⟩, step48144⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9561 : Forces 13 101 7 [3,6,0,1,0,4,0,0,0,0,5,2] [] Required := by
  refine advance 10 12 ?_ step21039
  decide +kernel

theorem step9562 : Forces 13 101 7 [3,0,6,1,0,4,0,0,0,0,5,2] [] Required := by
  refine collision 2 4 10 12 7 ?_
  decide +kernel

theorem step9563 : Forces 13 101 7 [3,0,0,1,6,4,0,0,0,0,5,2] [] Required := by
  refine collision 3 5 10 12 7 ?_
  decide +kernel

theorem step9564 : Forces 13 101 7 [3,0,0,1,0,4,6,0,0,0,5,2] [] Required := by
  refine priced 10003 [(233,p 0x65964a41c4a0c4482905922082),(465,p 0x65954941c420c3c72904922082),(697,p 0x6574c941c420c3c72904922082),(233,p 0x6554c841c420c3462904922082)] ?_
  decide +kernel

theorem step9565 : Forces 13 101 7 [3,0,0,1,0,4,0,6,0,0,5,2] [] Required := by
  refine priced 10001 [(667,p 0x65931282a49cc4482906962082),(666,p 0x65725282241cc3462904922082),(1334,p 0x1084)] ?_
  decide +kernel

theorem step9566 : Forces 13 101 7 [3,0,0,1,0,4,0,0,6,0,5,2] [] Required := by
  refine priced 80 [(1,p 0x64c524ca649cc3c729069a2882),(5,p 0x64c524ca649cc3c72906922082),(1,p 0x64c524ba649cc3c72906922082),(3,p 0x64c5249a649cc3c72905922082),(17,p 0x1084)] ?_
  decide +kernel

theorem step9567 : Forces 13 101 7 [3,0,0,1,0,4,0,0,0,6,5,2] [] Required := by
  refine priced 20 [(1,p 0x32ba641cc3c72905922082),(1,p 0x32aa241cc3c72905922082),(1,p 0x32aa241cc3c72904922082),(1,p 0x111ce70a1082)] ?_
  decide +kernel

theorem step3699 : Forces 13 101 6 [3,0,0,1,0,4,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step9560 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step9561⟩, step9562⟩, True.intro⟩, step9563⟩, True.intro⟩, step9564⟩, step9565⟩, step9566⟩, step9567⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1216 : Forces 13 101 5 [3,0,0,1,0,4,0,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step3691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step3692⟩, step3693⟩, True.intro⟩, step3694⟩, True.intro⟩, step3695⟩, step3696⟩, step3697⟩, step3698⟩, step3699⟩, True.intro⟩
  decide +kernel

theorem step3700 : Forces 13 101 6 [3,0,0,1,0,0,4,0,0,0,0,2] [5] Required := by
  refine priced 18 [(1,p 0x32cb2c9283934472905962882),(1,p 0x32cb299283913c62904922082),(1,p 0x32ca6990838f34529038e1882)] ?_
  decide +kernel

theorem step9568 : Forces 13 101 7 [3,5,0,1,0,0,4,0,0,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x1965964941c9a239482c518828c2),(1,p 0x196594c941c89e314824418820c2),(1,p 0x196534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step9569 : Forces 13 101 7 [3,5,6,1,0,0,4,0,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e4d11ca40a51852882942),(1,p 0x196594c941c89e3148),(1,p 0x196534c841c79a2948)] ?_
  decide +kernel

theorem step9570 : Forces 13 101 7 [3,5,0,1,6,0,4,0,0,0,0,2] [] Required := by
  refine priced 9999 [(179,p 0xcb2cb2520e4c8314418834618828c2),(357,p 0xcb2cb24a0e44831439882c518828c2),(178,p 0xcb2caa4a0e44831439882c518828c2),(357,p 0xcb2caa4a0e44731439882c518828c2),(1072,p 0x6554c8420318c),(178,p 0x64a5284210)] ?_
  decide +kernel

theorem step9571 : Forces 13 101 7 [3,5,0,1,0,6,4,0,0,0,0,2] [] Required := by
  refine priced 10000 [(476,p 0xcb2caa4a0e25062241482c418820c2),(159,p 0xcb2ca64a0e21061e394824418820c2),(794,p 0xcb2ca64a0e21061e314824418820c2),(158,p 0xcb2aa6420e21061e314824418820c2),(318,p 0x64a5284210)] ?_
  decide +kernel

theorem step9572 : Forces 13 101 7 [3,5,0,1,0,0,4,6,0,0,0,2] [] Required := by
  refine priced 10000 [(769,p 0xcb2c98940a49c9a2414834518828c2),(385,p 0xcb2a92940949c896294824418820c2),(384,p 0x64a528318c),(385,p 0x325294),(769,p 0x5ad6)] ?_
  decide +kernel

theorem step9573 : Forces 13 101 7 [3,5,0,1,0,0,4,0,6,0,0,2] [] Required := by
  refine priced 9997 [(588,p 0xcb262925ca41c99e39482c518828c2),(588,p 0xcb262925c941c99e39482c518820c2),(589,p 0xb5ac318c)] ?_
  decide +kernel

theorem step9574 : Forces 13 101 7 [3,5,0,1,0,0,4,0,0,6,0,2] [] Required := by
  refine priced 10003 [(1429,p 0xc98b51954941c89e39482c418820c2),(1428,p 0xb5ac4210)] ?_
  decide +kernel

theorem step9575 : Forces 13 101 7 [3,5,0,1,0,0,4,0,0,0,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step3701 : Forces 13 101 6 [3,5,0,1,0,0,4,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step9568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9569⟩, True.intro⟩, step9570⟩, step9571⟩, True.intro⟩, step9572⟩, step9573⟩, step9574⟩, step9575⟩, True.intro⟩
  decide +kernel

theorem step3702 : Forces 13 101 6 [3,0,5,1,0,0,4,0,0,0,0,2] [] Required := by
  refine priced 10000 [(263,p 0x1965964c41c9a241481ca3162882),(848,p 0x196594c941c89e314814a3122082),(29,p 0x196554c941c89e314814a3122082),(117,p 0x196554c941c89a294814a3122082),(176,p 0x196554c941c896294814a3122082),(29,p 0x196554c841c896294814a3122082),(117,p 0xcb29a2420e44b14a4122082)] ?_
  decide +kernel

theorem step3703 : Forces 13 101 6 [3,0,0,1,5,0,4,0,0,0,0,2] [] Required := by
  refine priced 10002 [(105,p 0x1965964b41c99062883106962882),(316,p 0x196595ca41c89062883106962882),(316,p 0x196595ca41c89062883105962882),(316,p 0x1965954941c89062873105962882),(52,p 0x1965544841c78e628731048a1082),(737,p 0x65525290a1082)] ?_
  decide +kernel

theorem step3704 : Forces 13 101 6 [3,0,0,1,0,5,4,0,0,0,0,2] [] Required := by
  refine priced 10002 [(714,p 0x1965954941c4a0c4472905922082),(715,p 0x196594c941c420c3c72904922082),(714,p 0xc94a50842038a1082)] ?_
  decide +kernel

theorem step3705 : Forces 13 101 6 [3,0,0,1,0,0,4,5,0,0,0,2] [] Required := by
  refine priced 9998 [(102,p 0x1965931281893934482906962882),(612,p 0x1965931281693934482906962882),(408,p 0x1965325281293913452904922082),(102,p 0x32c9294912c529048e1882),(205,p 0x32529418c60a1082),(306,p 0x19294a0a1082),(204,p 0x316b0a1082)] ?_
  decide +kernel

theorem step3706 : Forces 13 101 6 [3,0,0,1,0,0,4,0,5,0,0,2] [] Required := by
  refine priced 10001 [(417,p 0x1964c524c9483933c72905962882),(208,p 0x1964c524a9283933c72905962882),(625,p 0x1964c524a9283933c72905922082),(625,p 0x316b0a1082)] ?_
  decide +kernel

theorem step3707 : Forces 13 101 6 [3,0,0,1,0,0,4,0,0,5,0,2] [] Required := by
  refine priced 16 [(2,p 0x19316a32a9483913c72905922082),(1,p 0x64c5a8890838f2c529048a1082)] ?_
  decide +kernel

theorem step9576 : Forces 13 101 7 [3,0,0,1,0,0,4,0,0,0,5,2] [6] Required := by
  refine priced 18 [(1,p 0xcb2c9283934472905962882),(1,p 0xcb299283913c62904922082),(1,p 0xca6990838f34529038e1882)] ?_
  decide +kernel

theorem step48145 : Forces 13 101 9 [3,6,0,1,0,0,4,0,0,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c9a239482c518828c2),(1,p 0x6594c941c89e314824418820c2),(1,p 0x6534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step48146 : Forces 13 101 9 [3,6,8,1,0,0,4,0,0,0,5,2] [] Required := by
  refine collision 0 2 2 4 9 ?_
  decide +kernel

theorem step48147 : Forces 13 101 9 [3,6,0,1,8,0,4,0,0,0,5,2] [] Required := by
  refine collision 0 2 3 5 9 ?_
  decide +kernel

theorem step48148 : Forces 13 101 9 [3,6,0,1,0,8,4,0,0,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x32ca64a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step164481 : Forces 13 101 11 [3,6,0,1,0,0,4,8,0,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step164482 : Forces 13 101 11 [3,6,10,1,0,0,4,8,0,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x65925281293913c52902946),(1,p 0x65525281293913c52902946)] ?_
  decide +kernel

theorem step164483 : Forces 13 101 11 [3,6,0,1,10,0,4,8,0,0,5,2] [] Required := by
  refine priced 10001 [(536,p 0x1964c4a05a4e4c8314418834618828c2),(357,p 0x1964c4a04a4e44831439882c518828c2),(178,p 0x653252822318a24418818c2)] ?_
  decide +kernel

theorem step251569 : Forces 13 101 12 [3,6,0,1,0,10,4,8,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step251570 : Forces 13 101 12 [3,6,11,1,0,10,4,8,0,0,5,2] [] Required := by
  refine collision 2 4 6 8 12 ?_
  decide +kernel

theorem step251571 : Forces 13 101 12 [3,6,0,1,11,10,4,8,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 12 ?_
  decide +kernel

theorem step251572 : Forces 13 101 12 [3,6,0,1,0,10,4,8,11,0,5,2] [] Required := by
  refine priced 10001 [(625,p 0x64c52462902d4722414834518828c2),(313,p 0x325a9229481a314824418820c2),(312,p 0x1929491a314824418820c2)] ?_
  decide +kernel

theorem step403274 : Forces 13 101 14 [3,6,0,1,0,10,4,8,0,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step403275 : Forces 13 101 14 [3,6,13,1,0,10,4,8,0,11,5,2] [] Required := by
  refine collision 0 3 5 8 22 ?_
  decide +kernel

theorem step403276 : Forces 13 101 14 [3,6,0,1,13,10,4,8,0,11,5,2] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step403277 : Forces 13 101 14 [3,6,0,1,0,10,4,8,13,11,5,2] [] Required := by
  refine priced 9999 [(769,p 0x2241482c518828c2),(513,p 0x1a294824418820c2)] ?_
  decide +kernel

theorem step348000 : Forces 13 101 13 [3,6,0,1,0,10,4,8,0,11,5,2] [] Required := by
  refine splitGap ?_ step403274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403275⟩, True.intro⟩, step403276⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403277⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251573 : Forces 13 101 12 [3,6,0,1,0,10,4,8,0,11,5,2] [] Required := by
  refine advance 6 8 ?_ step348000
  decide +kernel

theorem step164484 : Forces 13 101 11 [3,6,0,1,0,10,4,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step251569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251570⟩, True.intro⟩, step251571⟩, True.intro⟩, True.intro⟩, True.intro⟩, step251572⟩, step251573⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164485 : Forces 13 101 11 [3,6,0,1,0,0,4,8,10,0,5,2] [] Required := by
  refine priced 33 [(2,p 0x19314918a40a51c9a239482c518828c2),(1,p 0x19314916a40a51c9a239482c518828c2),(1,p 0x64a52489a294824418820c2)] ?_
  decide +kernel

theorem step251574 : Forces 13 101 12 [3,6,0,1,0,0,4,8,0,10,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step251575 : Forces 13 101 12 [3,6,11,1,0,0,4,8,0,10,5,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step251576 : Forces 13 101 12 [3,6,0,1,11,0,4,8,0,10,5,2] [] Required := by
  refine collision 3 5 6 8 12 ?_
  decide +kernel

theorem step251577 : Forces 13 101 12 [3,6,0,1,0,11,4,8,0,10,5,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step251578 : Forces 13 101 12 [3,6,0,1,0,0,4,8,11,10,5,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step164486 : Forces 13 101 11 [3,6,0,1,0,0,4,8,0,10,5,2] [] Required := by
  refine splitGap ?_ step251574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251575⟩, True.intro⟩, step251576⟩, step251577⟩, True.intro⟩, True.intro⟩, step251578⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98460 : Forces 13 101 10 [3,6,0,1,0,0,4,8,0,0,5,2] [] Required := by
  refine splitGap ?_ step164481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164482⟩, True.intro⟩, step164483⟩, step164484⟩, True.intro⟩, True.intro⟩, step164485⟩, step164486⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48149 : Forces 13 101 9 [3,6,0,1,0,0,4,8,0,0,5,2] [] Required := by
  refine advance 0 2 ?_ step98460
  decide +kernel

theorem step48150 : Forces 13 101 9 [3,6,0,1,0,0,4,0,8,0,5,2] [] Required := by
  refine priced 8 [(1,p 0x32629254a41c99e39482c518820c2)] ?_
  decide +kernel

theorem step48151 : Forces 13 101 9 [3,6,0,1,0,0,4,0,0,8,5,2] [] Required := by
  refine priced 10003 [(1429,p 0x1954941c89e39482c418820c2),(1428,p 0x4210)] ?_
  decide +kernel

theorem step21040 : Forces 13 101 8 [3,6,0,1,0,0,4,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step48145 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48146⟩, True.intro⟩, step48147⟩, step48148⟩, True.intro⟩, step48149⟩, step48150⟩, step48151⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9577 : Forces 13 101 7 [3,6,0,1,0,0,4,0,0,0,5,2] [] Required := by
  refine advance 10 12 ?_ step21040
  decide +kernel

theorem step9578 : Forces 13 101 7 [3,0,6,1,0,0,4,0,0,0,5,2] [] Required := by
  refine collision 2 4 10 12 7 ?_
  decide +kernel

theorem step9579 : Forces 13 101 7 [3,0,0,1,6,0,4,0,0,0,5,2] [] Required := by
  refine collision 3 5 10 12 7 ?_
  decide +kernel

theorem step9580 : Forces 13 101 7 [3,0,0,1,0,6,4,0,0,0,5,2] [] Required := by
  refine priced 10003 [(233,p 0x65964a41c4a0c4482905922082),(465,p 0x65954941c420c3c72904922082),(697,p 0x6574c941c420c3c72904922082),(233,p 0x6554c841c420c3462904922082)] ?_
  decide +kernel

theorem step9581 : Forces 13 101 7 [3,0,0,1,0,0,4,6,0,0,5,2] [] Required := by
  refine priced 10004 [(152,p 0x659312818939544829079a2882),(404,p 0x659312818939344829079a2882),(151,p 0x65931281893934482905962082),(51,p 0x65929281293912c52904922082),(303,p 0xc9294912c52904922082),(50,p 0x5a9418c60a1082)] ?_
  decide +kernel

theorem step9582 : Forces 13 101 7 [3,0,0,1,0,0,4,0,6,0,5,2] [] Required := by
  refine priced 10000 [(250,p 0x64c524c9883933c72905962882),(583,p 0x64c524a9283933c72905962882),(417,p 0x64c524a9283933c72904922082)] ?_
  decide +kernel

theorem step9583 : Forces 13 101 7 [3,0,0,1,0,0,4,0,0,6,5,2] [] Required := by
  refine priced 10003 [(1429,p 0x32a9283913c72905922082),(714,p 0x1121070a1082)] ?_
  decide +kernel

theorem step3708 : Forces 13 101 6 [3,0,0,1,0,0,4,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step9576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step9577⟩, step9578⟩, True.intro⟩, step9579⟩, step9580⟩, True.intro⟩, step9581⟩, step9582⟩, step9583⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1217 : Forces 13 101 5 [3,0,0,1,0,0,4,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step3700 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step3701⟩, step3702⟩, True.intro⟩, step3703⟩, step3704⟩, True.intro⟩, step3705⟩, step3706⟩, step3707⟩, step3708⟩, True.intro⟩
  decide +kernel

theorem step3709 : Forces 13 101 6 [3,0,0,1,0,0,0,4,0,0,0,2] [5] Required := by
  refine priced 18 [(1,p 0x32cb262504d34472905962882),(1,p 0x32cb24a504d13c62904922082),(1,p 0x32ca64a5044f34529038e1882)] ?_
  decide +kernel

theorem step3710 : Forces 13 101 6 [3,5,0,1,0,0,0,4,0,0,0,2] [] Required := by
  refine priced 10001 [(625,p 0x1965931282a9a2414834518828c2),(312,p 0x1965729282689a314824418820c2),(157,p 0x1965729282289a314824418820c2),(156,p 0x1965525282289a314824418820c2),(313,p 0x64a52839ce),(1406,p 0x5ad6)] ?_
  decide +kernel

theorem step3711 : Forces 13 101 6 [3,0,5,1,0,0,0,4,0,0,0,2] [] Required := by
  refine priced 10004 [(31,p 0x19659312832ca2414820a3162882),(62,p 0x196593128329a2394818a3162882),(308,p 0x1965931282689e314818a3122082),(772,p 0x1965529282689e314814a3122082),(308,p 0x1965529282689a314814a3122082),(62,p 0x1965525282689a294814a3122082),(31,p 0x1965525282289a294814a3122082),(62,p 0x19655252822896294814a3122082)] ?_
  decide +kernel

theorem step3712 : Forces 13 101 6 [3,0,0,1,5,0,0,4,0,0,0,2] [] Required := by
  refine priced 10003 [(526,p 0x1965931282a99062883106962882),(527,p 0x196592d282689062873105962882),(526,p 0x19294a0a1082)] ?_
  decide +kernel

theorem step3713 : Forces 13 101 6 [3,0,0,1,0,5,0,4,0,0,0,2] [] Required := by
  refine priced 10004 [(97,p 0x1965931282e51cc44829069a3082),(388,p 0x1965931282e51cc44829069a2882),(98,p 0x1965931282a49cc44829069a2882),(145,p 0x196592d282649cc3462904922082),(437,p 0x1965525282241cc3462904922082),(291,p 0x19294a0a1082),(583,p 0xb5ac1084)] ?_
  decide +kernel

theorem step3714 : Forces 13 101 6 [3,0,0,1,0,0,5,4,0,0,0,2] [] Required := by
  refine priced 9998 [(102,p 0x1965931281893934482906962882),(612,p 0x1965931281693934482906962882),(408,p 0x1965325281293913452904922082),(102,p 0x32c9294912c529048e1882),(205,p 0x32529418c60a1082),(306,p 0x19294a0a1082),(204,p 0x316b0a1082)] ?_
  decide +kernel

theorem step3715 : Forces 13 101 6 [3,0,0,1,0,0,0,4,5,0,0,2] [] Required := by
  refine priced 5001 [(22,p 0x1964c52462906554c82906962882),(403,p 0x1964c52462905534472906962882),(15,p 0x1964c52462904d33462904922082),(110,p 0x1964a52452904d12c52904922082),(264,p 0x62d618c60a1082)] ?_
  decide +kernel

theorem step3716 : Forces 13 101 6 [3,0,0,1,0,0,0,4,0,5,0,2] [] Required := by
  refine priced 10000 [(645,p 0x19316a3262505534482906962882),(323,p 0x19316a3252504d13462905922082),(161,p 0x19316a2a52504513462904922082),(161,p 0x3262d444631848a1082),(323,p 0xc96b50f18c60a1082)] ?_
  decide +kernel

theorem step9584 : Forces 13 101 7 [3,0,0,1,0,0,0,4,0,0,5,2] [6] Required := by
  refine priced 18 [(1,p 0xcb262504d34472905962882),(1,p 0xcb24a504d13c62904922082),(1,p 0xca64a5044f34529038e1882)] ?_
  decide +kernel

theorem step48152 : Forces 13 101 9 [3,6,0,1,0,0,0,4,0,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x6593128269a239482c518828c2),(1,p 0x65925282689e314824418820c2),(1,p 0x65325282279a29481c318818c2)] ?_
  decide +kernel

theorem step48153 : Forces 13 101 9 [3,6,8,1,0,0,0,4,0,0,5,2] [] Required := by
  refine collision 0 2 2 4 9 ?_
  decide +kernel

theorem step48154 : Forces 13 101 9 [3,6,0,1,8,0,0,4,0,0,5,2] [] Required := by
  refine collision 0 2 3 5 9 ?_
  decide +kernel

theorem step48155 : Forces 13 101 9 [3,6,0,1,0,8,0,4,0,0,5,2] [] Required := by
  refine priced 10001 [(625,p 0x32c98941524e622414834518828c2),(417,p 0x32b94941320e61a314824418820c2),(208,p 0x32a92941120e61a314824418820c2),(208,p 0xa52839ce),(209,p 0x5294)] ?_
  decide +kernel

theorem step48156 : Forces 13 101 9 [3,6,0,1,0,0,8,4,0,0,5,2] [] Required := by
  refine priced 10000 [(256,p 0x32c98940c49caa2414834518828c2),(513,p 0x32c98940a49c9a2414834518828c2),(385,p 0x194c94a0896294824418820c2),(128,p 0xa528318c)] ?_
  decide +kernel

theorem step48157 : Forces 13 101 9 [3,6,0,1,0,0,0,4,8,0,5,2] [] Required := by
  refine priced 10002 [(27,p 0x32629231482a9a2394834618830c2),(826,p 0x3262923148269a239482c518828c2),(320,p 0x32629229482699a314824418820c2),(54,p 0x294a22796294824418820c2),(213,p 0x1e318c)] ?_
  decide +kernel

theorem step164487 : Forces 13 101 11 [3,6,0,1,0,0,0,4,0,8,5,2] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step164488 : Forces 13 101 11 [3,6,10,1,0,0,0,4,0,8,5,2] [] Required := by
  refine priced 3 [(1,p 0x1325282279a2948)] ?_
  decide +kernel

theorem step164489 : Forces 13 101 11 [3,6,0,1,10,0,0,4,0,8,5,2] [] Required := by
  refine priced 10003 [(526,p 0xc989415447314398834518828c2),(527,p 0xc96941344731439882c518828c2),(526,p 0x25291e318c),(1579,p 0x1e318c)] ?_
  decide +kernel

theorem step251579 : Forces 13 101 12 [3,6,0,1,0,10,0,4,0,8,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step251580 : Forces 13 101 12 [3,6,11,1,0,10,0,4,0,8,5,2] [] Required := by
  refine priced 10002 [(327,p 0x64c4a0992731118a40c51862882942),(65,p 0xc96941320e61a2948),(850,p 0xa92941120e61a2948),(1830,p 0x992940839c314a)] ?_
  decide +kernel

theorem step251581 : Forces 13 101 12 [3,6,0,1,11,10,0,4,0,8,5,2] [] Required := by
  refine priced 10 [(1,p 0x64c4a0990730839441c834518828c2),(1,p 0x94a439ce)] ?_
  decide +kernel

theorem step251582 : Forces 13 101 12 [3,6,0,1,0,10,11,4,0,8,5,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step251583 : Forces 13 101 12 [3,6,0,1,0,10,0,4,11,8,5,2] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step164490 : Forces 13 101 11 [3,6,0,1,0,10,0,4,0,8,5,2] [] Required := by
  refine splitGap ?_ step251579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251580⟩, True.intro⟩, step251581⟩, True.intro⟩, step251582⟩, True.intro⟩, step251583⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164491 : Forces 13 101 11 [3,6,0,1,0,0,10,4,0,8,5,2] [] Required := by
  refine priced 49 [(3,p 0xc98940b49c9a2414834518828c2),(1,p 0xc94940949c89a31482c418820c2),(2,p 0x5494a089a314824418820c2)] ?_
  decide +kernel

theorem step164492 : Forces 13 101 11 [3,6,0,1,0,0,0,4,10,8,5,2] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step98461 : Forces 13 101 10 [3,6,0,1,0,0,0,4,0,8,5,2] [] Required := by
  refine splitGap ?_ step164487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164488⟩, True.intro⟩, step164489⟩, step164490⟩, step164491⟩, True.intro⟩, step164492⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48158 : Forces 13 101 9 [3,6,0,1,0,0,0,4,0,8,5,2] [] Required := by
  refine advance 0 2 ?_ step98461
  decide +kernel

theorem step21041 : Forces 13 101 8 [3,6,0,1,0,0,0,4,0,0,5,2] [] Required := by
  refine splitGap ?_ step48152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48153⟩, True.intro⟩, step48154⟩, step48155⟩, step48156⟩, True.intro⟩, step48157⟩, step48158⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9585 : Forces 13 101 7 [3,6,0,1,0,0,0,4,0,0,5,2] [] Required := by
  refine advance 10 12 ?_ step21041
  decide +kernel

theorem step9586 : Forces 13 101 7 [3,0,6,1,0,0,0,4,0,0,5,2] [] Required := by
  refine collision 2 4 10 12 7 ?_
  decide +kernel

theorem step9587 : Forces 13 101 7 [3,0,0,1,6,0,0,4,0,0,5,2] [] Required := by
  refine collision 3 5 10 12 7 ?_
  decide +kernel

theorem step9588 : Forces 13 101 7 [3,0,0,1,0,6,0,4,0,0,5,2] [] Required := by
  refine priced 10001 [(667,p 0x65931282a49cc4482906962082),(666,p 0x65725282241cc3462904922082),(1334,p 0x1084)] ?_
  decide +kernel

theorem step9589 : Forces 13 101 7 [3,0,0,1,0,0,6,4,0,0,5,2] [] Required := by
  refine priced 10004 [(152,p 0x659312818939544829079a2882),(404,p 0x659312818939344829079a2882),(151,p 0x65931281893934482905962082),(51,p 0x65929281293912c52904922082),(303,p 0xc9294912c52904922082),(50,p 0x5a9418c60a1082)] ?_
  decide +kernel

theorem step9590 : Forces 13 101 7 [3,0,0,1,0,0,0,4,6,0,5,2] [] Required := by
  refine priced 10000 [(889,p 0x64c52462904d34472905962882),(222,p 0x64c52462904d33462905922082),(222,p 0x631848a1082)] ?_
  decide +kernel

theorem step9591 : Forces 13 101 7 [3,0,0,1,0,0,0,4,0,6,5,2] [] Required := by
  refine priced 10004 [(538,p 0x3262505d34482906962882),(484,p 0x325a504513462905922082),(53,p 0x2a4a504513462904922082),(162,p 0x44f2c529048a1082),(295,p 0x44d2c529048a1082),(162,p 0x1118c60a1082),(618,p 0x18c60a1082)] ?_
  decide +kernel

theorem step3717 : Forces 13 101 6 [3,0,0,1,0,0,0,4,0,0,5,2] [] Required := by
  refine splitGap ?_ step9584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step9585⟩, step9586⟩, True.intro⟩, step9587⟩, step9588⟩, step9589⟩, True.intro⟩, step9590⟩, step9591⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1218 : Forces 13 101 5 [3,0,0,1,0,0,0,4,0,0,0,2] [] Required := by
  refine splitGap ?_ step3709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step3710⟩, step3711⟩, True.intro⟩, step3712⟩, step3713⟩, step3714⟩, True.intro⟩, step3715⟩, step3716⟩, step3717⟩, True.intro⟩
  decide +kernel

theorem step1219 : Forces 13 101 5 [3,0,0,1,0,0,0,0,4,0,0,2] [] Required := by
  refine priced 10000 [(303,p 0x32c98a4995533c72906962882),(152,p 0x32c98a4994d33c72905962882),(151,p 0x32c98a4974d33c72905962882),(152,p 0x32c98a4974d33c72905922082),(454,p 0x32c98a4954d33c72905922082),(758,p 0x2d6b0a1082)] ?_
  decide +kernel

end Pure13L101
