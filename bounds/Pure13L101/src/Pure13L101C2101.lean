import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step3718 : Forces 13 101 6 [3,0,0,1,0,0,0,0,0,4,0,2] [5] Required := by
  refine priced 18 [(1,p 0x3262d46594d34472905962882),(1,p 0x3262d46534d13c62904922082),(1,p 0x3262d44d344f34529038e1882)] ?_
  decide +kernel

theorem step9592 : Forces 13 101 7 [3,5,0,1,0,0,0,0,0,4,0,2] [6] Required := by
  refine priced 18 [(1,p 0x19316a32ca69a239482c518828c2),(1,p 0x19316a329a689e314824418820c2),(1,p 0x19316a269a279a29481c318818c2)] ?_
  decide +kernel

theorem step9593 : Forces 13 101 7 [3,5,6,1,0,0,0,0,0,4,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b5196534d11ca40a51852882942),(1,p 0x19316a329a689e3148),(1,p 0x19316a269a279a2948)] ?_
  decide +kernel

theorem step9594 : Forces 13 101 7 [3,5,0,1,6,0,0,0,0,4,0,2] [] Required := by
  refine priced 9999 [(179,p 0xc98b5196554c8314418834618828c2),(357,p 0xc98b51965344831439882c518828c2),(178,p 0xc98b51955344831439882c518828c2),(357,p 0xc98b51955344731439882c518828c2),(1072,p 0x316b2689e318c),(178,p 0x316b2239ce)] ?_
  decide +kernel

theorem step9595 : Forces 13 101 7 [3,5,0,1,0,6,0,0,0,4,0,2] [] Required := by
  refine priced 10001 [(117,p 0xc98b51965728e622414834618830c2),(526,p 0xc98b51955320e61e39482c418820c2),(117,p 0xc98b51955320e61e394824418820c2),(527,p 0xc98b51955120e61e394824418820c2),(58,p 0xc98b51755120e61e394824418820c2),(59,p 0xc98b51755120e61a314824418820c2),(58,p 0xc98b5174d120e61a314824418820c2),(1053,p 0xb5ac4210)] ?_
  decide +kernel

theorem step9596 : Forces 13 101 7 [3,5,0,1,0,0,6,0,0,4,0,2] [] Required := by
  refine priced 10003 [(1429,p 0xc98b51954941c89e39482c418820c2),(1428,p 0xb5ac4210)] ?_
  decide +kernel

theorem step9597 : Forces 13 101 7 [3,5,0,1,0,0,0,6,0,4,0,2] [] Required := by
  refine priced 16 [(1,p 0xc98b51931282a9a2414834518828c2),(1,p 0xc98b51729282289a314824418820c2),(1,p 0xc5ac39ce),(1,p 0x5ad6)] ?_
  decide +kernel

theorem step9598 : Forces 13 101 7 [3,5,0,1,0,0,0,0,6,4,0,2] [] Required := by
  refine priced 10003 [(33,p 0xc98b50c5a4caa9a2394834618830c2),(228,p 0xc98b50c5a4baa9a239482c518828c2),(195,p 0xc98b50c5a4aaa89e31482c518828c2),(98,p 0xc98b50c5a4aa689e31482c518820c2),(749,p 0xc98b50c5a4aa689e314824418818c2),(98,p 0xc98b50c5a4aa279e314824418818c2),(260,p 0xc98b50b5a499e79a29481c318818c2),(33,p 0x79a294a)] ?_
  decide +kernel

theorem step9599 : Forces 13 101 7 [3,5,0,1,0,0,0,0,0,4,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step3719 : Forces 13 101 6 [3,5,0,1,0,0,0,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step9592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9593⟩, True.intro⟩, step9594⟩, step9595⟩, step9596⟩, step9597⟩, step9598⟩, True.intro⟩, step9599⟩, True.intro⟩
  decide +kernel

theorem step3720 : Forces 13 101 6 [3,0,5,1,0,0,0,0,0,4,0,2] [] Required := by
  refine priced 10002 [(168,p 0x19316a32caeaa2414820a31a3082),(207,p 0x19316a32baa89e314818a3162882),(142,p 0x19316a32aa689e314818a3122082),(265,p 0x19316a32aa289e314818a3122082),(142,p 0x19316a32aa289e314814a3122082),(206,p 0x19316a32aa289a294814a3122082),(214,p 0x19316a2aaa2896294814a3122082),(142,p 0xc98b5154d144b14a4122082),(271,p 0x64c5a889e318c)] ?_
  decide +kernel

theorem step3721 : Forces 13 101 6 [3,0,0,1,5,0,0,0,0,4,0,2] [] Required := by
  refine priced 10000 [(765,p 0x19316a32caa89062883106962882),(102,p 0x19316a32aa288e62873105962882),(102,p 0x19316a32aa288e62873105922082),(102,p 0x19316a32aa278e62873105922082),(153,p 0x3262d44d13cd18c50a1082),(358,p 0x64c5a84a521ce70a1082)] ?_
  decide +kernel

theorem step3722 : Forces 13 101 6 [3,0,0,1,0,5,0,0,0,4,0,2] [] Required := by
  refine priced 10001 [(59,p 0x19316a32caa51cc44829069a3082),(119,p 0x19316a32caa51cc4482906962082),(59,p 0x19316a32caa49cc4482906962082),(236,p 0x19316a32ba641cc3c72905922082),(770,p 0x19316a32aa241cc3c72904922082),(236,p 0x19316a2a9a241cc3462904922082),(355,p 0x62d621080a1082),(178,p 0xb5ac4210)] ?_
  decide +kernel

theorem step3723 : Forces 13 101 6 [3,0,0,1,0,0,5,0,0,4,0,2] [] Required := by
  refine priced 10003 [(286,p 0x19316a32c9683934482906962882),(857,p 0x19316a32a9283913c72905922082),(286,p 0x19316a2a890838f2c52904921082),(285,p 0x19316a22420e18c60a1082)] ?_
  decide +kernel

theorem step3724 : Forces 13 101 6 [3,0,0,1,0,0,0,5,0,4,0,2] [] Required := by
  refine priced 10000 [(645,p 0x19316a3262505534482906962882),(323,p 0x19316a3252504d13462905922082),(161,p 0x19316a2a52504513462904922082),(161,p 0x3262d444631848a1082),(323,p 0xc96b50f18c60a1082)] ?_
  decide +kernel

theorem step3725 : Forces 13 101 6 [3,0,0,1,0,0,0,0,5,4,0,2] [] Required := by
  refine priced 9999 [(81,p 0x19316a18b4995533c72905962882),(488,p 0x19316a18b4995533c72905922082),(732,p 0x19316a18b4954cf3c72905922082),(81,p 0x19316a18b4954cf3462905922082),(81,p 0x19316a18b4953cf34629048a1082),(41,p 0x62d618c60a1082)] ?_
  decide +kernel

theorem step3726 : Forces 13 101 6 [3,0,0,1,0,0,0,0,0,4,5,2] [] Required := by
  refine priced 10000 [(185,p 0x6595513c72906962882),(185,p 0x6594d13c72906962082),(186,p 0x6594d13c72905962082),(555,p 0x6574d13c72905922082),(185,p 0x4d144f2c529048a1082),(185,p 0x4d13cf2c529048a1082),(186,p 0x113cf2c529048a1082),(740,p 0x44f18c60a1082)] ?_
  decide +kernel

theorem step1220 : Forces 13 101 5 [3,0,0,1,0,0,0,0,0,4,0,2] [] Required := by
  refine splitGap ?_ step3718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step3719⟩, step3720⟩, True.intro⟩, step3721⟩, step3722⟩, step3723⟩, step3724⟩, step3725⟩, True.intro⟩, step3726⟩, True.intro⟩
  decide +kernel

theorem step3727 : Forces 13 101 6 [3,0,0,1,0,0,0,0,0,0,4,2] [5] Required := by
  refine priced 18 [(1,p 0x196594d34472905962882),(1,p 0x196534d13c62904922082),(1,p 0x194d344f34529038e1882)] ?_
  decide +kernel

theorem step21042 : Forces 13 101 8 [3,5,0,1,0,0,0,0,0,0,4,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca69a239482c518828c2),(1,p 0xcb29a689e314824418820c2),(1,p 0xca69a279a29481c318818c2)] ?_
  decide +kernel

theorem step21043 : Forces 13 101 8 [3,5,7,1,0,0,0,0,0,0,4,2] [] Required := by
  refine collision 0 2 2 4 8 ?_
  decide +kernel

theorem step21044 : Forces 13 101 8 [3,5,0,1,7,0,0,0,0,0,4,2] [] Required := by
  refine collision 0 2 3 5 8 ?_
  decide +kernel

theorem step98462 : Forces 13 101 10 [3,5,0,1,0,7,0,0,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x65965324e62239482c518828c2),(1,p 0x6594d320e61e314824418820c2),(1,p 0x6534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step98463 : Forces 13 101 10 [3,5,9,1,0,7,0,0,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x32cb299273111ca40a51852882942),(1,p 0x6594d320e61e3148),(1,p 0x6534d11ce61a2948)] ?_
  decide +kernel

theorem step98464 : Forces 13 101 10 [3,5,0,1,9,7,0,0,0,0,4,2] [] Required := by
  refine priced 10000 [(789,p 0x32cb2992730839441c834618828c2),(264,p 0x32ca6890730739439c824418818c2),(263,p 0xca689e39cc)] ?_
  decide +kernel

theorem step164493 : Forces 13 101 11 [3,5,0,1,0,7,9,0,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step164494 : Forces 13 101 11 [3,5,10,1,0,7,9,0,0,0,4,2] [] Required := by
  refine collision 1 4 5 7 16 ?_
  decide +kernel

theorem step164495 : Forces 13 101 11 [3,5,0,1,10,7,9,0,0,0,4,2] [] Required := by
  refine priced 10002 [(385,p 0x196572507128308414420834618830c2),(384,p 0x6594c941c420c2c518820c2),(385,p 0x6574c841c420c24418820c2),(2692,p 0xaa64210)] ?_
  decide +kernel

theorem step251584 : Forces 13 101 12 [3,5,0,1,0,7,9,10,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step251585 : Forces 13 101 12 [3,5,11,1,0,7,9,10,0,0,4,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step251586 : Forces 13 101 12 [3,5,0,1,11,7,9,10,0,0,4,2] [] Required := by
  refine collision 3 6 6 8 19 ?_
  decide +kernel

theorem step348001 : Forces 13 101 13 [3,5,0,1,0,7,9,10,11,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step348002 : Forces 13 101 13 [3,5,12,1,0,7,9,10,11,0,4,2] [] Required := by
  refine collision 0 4 7 9 21 ?_
  decide +kernel

theorem step348003 : Forces 13 101 13 [3,5,0,1,12,7,9,10,11,0,4,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step348004 : Forces 13 101 13 [3,5,0,1,0,7,9,10,11,12,4,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step251587 : Forces 13 101 12 [3,5,0,1,0,7,9,10,11,0,4,2] [] Required := by
  refine splitGap ?_ step348001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348002⟩, True.intro⟩, step348003⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step348004⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348005 : Forces 13 101 13 [3,5,0,1,0,7,9,10,0,11,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step348006 : Forces 13 101 13 [3,5,12,1,0,7,9,10,0,11,4,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step348007 : Forces 13 101 13 [3,5,0,1,12,7,9,10,0,11,4,2] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step403278 : Forces 13 101 14 [3,5,0,1,0,7,9,10,12,11,4,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step403279 : Forces 13 101 14 [3,5,13,1,0,7,9,10,12,11,4,2] [] Required := by
  refine collision 0 4 7 9 22 ?_
  decide +kernel

theorem step403280 : Forces 13 101 14 [3,5,0,1,13,7,9,10,12,11,4,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step348008 : Forces 13 101 13 [3,5,0,1,0,7,9,10,12,11,4,2] [] Required := by
  refine splitGap ?_ step403278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403279⟩, True.intro⟩, step403280⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251588 : Forces 13 101 12 [3,5,0,1,0,7,9,10,0,11,4,2] [] Required := by
  refine splitGap ?_ step348005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348006⟩, True.intro⟩, step348007⟩, True.intro⟩, True.intro⟩, True.intro⟩, step348008⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164496 : Forces 13 101 11 [3,5,0,1,0,7,9,10,0,0,4,2] [] Required := by
  refine splitGap ?_ step251584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251585⟩, True.intro⟩, step251586⟩, True.intro⟩, True.intro⟩, True.intro⟩, step251587⟩, step251588⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251589 : Forces 13 101 12 [3,5,0,1,0,7,9,0,10,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step251590 : Forces 13 101 12 [3,5,11,1,0,7,9,0,10,0,4,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step251591 : Forces 13 101 12 [3,5,0,1,11,7,9,0,10,0,4,2] [] Required := by
  refine priced 10002 [(417,p 0xc98a4992907128308414420834518828c2),(833,p 0x32629254941c420c2c418820c2)] ?_
  decide +kernel

theorem step348009 : Forces 13 101 13 [3,5,0,1,0,7,9,11,10,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step348010 : Forces 13 101 13 [3,5,12,1,0,7,9,11,10,0,4,2] [] Required := by
  refine collision 0 4 7 9 21 ?_
  decide +kernel

theorem step348011 : Forces 13 101 13 [3,5,0,1,12,7,9,11,10,0,4,2] [] Required := by
  refine collision 3 6 6 8 20 ?_
  decide +kernel

theorem step348012 : Forces 13 101 13 [3,5,0,1,0,7,9,11,10,12,4,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step251592 : Forces 13 101 12 [3,5,0,1,0,7,9,11,10,0,4,2] [] Required := by
  refine splitGap ?_ step348009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348010⟩, True.intro⟩, step348011⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step348012⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251593 : Forces 13 101 12 [3,5,0,1,0,7,9,0,10,11,4,2] [] Required := by
  refine priced 7 [(1,p 0x2a4a0e21061e39482c418820c2)] ?_
  decide +kernel

theorem step164497 : Forces 13 101 11 [3,5,0,1,0,7,9,0,10,0,4,2] [] Required := by
  refine splitGap ?_ step251589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251590⟩, True.intro⟩, step251591⟩, True.intro⟩, True.intro⟩, step251592⟩, True.intro⟩, step251593⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164498 : Forces 13 101 11 [3,5,0,1,0,7,9,0,0,10,4,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step98465 : Forces 13 101 10 [3,5,0,1,0,7,9,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step164493 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164494⟩, True.intro⟩, step164495⟩, True.intro⟩, True.intro⟩, step164496⟩, step164497⟩, step164498⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164499 : Forces 13 101 11 [3,5,0,1,0,7,0,9,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step164500 : Forces 13 101 11 [3,5,10,1,0,7,0,9,0,0,4,2] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step164501 : Forces 13 101 11 [3,5,0,1,10,7,0,9,0,0,4,2] [] Required := by
  refine priced 10000 [(455,p 0x1964c4a0b92730839441c834618828c2),(454,p 0x1964c4a0992730839441c834618828c2)] ?_
  decide +kernel

theorem step251594 : Forces 13 101 12 [3,5,0,1,0,7,10,9,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step251595 : Forces 13 101 12 [3,5,11,1,0,7,10,9,0,0,4,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step251596 : Forces 13 101 12 [3,5,0,1,11,7,10,9,0,0,4,2] [] Required := by
  refine collision 3 6 6 8 19 ?_
  decide +kernel

theorem step348013 : Forces 13 101 13 [3,5,0,1,0,7,10,9,11,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step348014 : Forces 13 101 13 [3,5,12,1,0,7,10,9,11,0,4,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step348015 : Forces 13 101 13 [3,5,0,1,12,7,10,9,11,0,4,2] [] Required := by
  refine collision 3 6 7 9 20 ?_
  decide +kernel

theorem step348016 : Forces 13 101 13 [3,5,0,1,0,7,10,9,11,12,4,2] [] Required := by
  refine priced 7 [(1,p 0x1e39482c418820c2)] ?_
  decide +kernel

theorem step251597 : Forces 13 101 12 [3,5,0,1,0,7,10,9,11,0,4,2] [] Required := by
  refine splitGap ?_ step348013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348014⟩, True.intro⟩, step348015⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step348016⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251598 : Forces 13 101 12 [3,5,0,1,0,7,10,9,0,11,4,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step164502 : Forces 13 101 11 [3,5,0,1,0,7,10,9,0,0,4,2] [] Required := by
  refine splitGap ?_ step251594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251595⟩, True.intro⟩, step251596⟩, True.intro⟩, True.intro⟩, True.intro⟩, step251597⟩, step251598⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251599 : Forces 13 101 12 [3,5,0,1,0,7,0,9,10,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step251600 : Forces 13 101 12 [3,5,11,1,0,7,0,9,10,0,4,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step251601 : Forces 13 101 12 [3,5,0,1,11,7,0,9,10,0,4,2] [] Required := by
  refine collision 3 6 7 9 19 ?_
  decide +kernel

theorem step348017 : Forces 13 101 13 [3,5,0,1,0,7,11,9,10,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step348018 : Forces 13 101 13 [3,5,12,1,0,7,11,9,10,0,4,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step348019 : Forces 13 101 13 [3,5,0,1,12,7,11,9,10,0,4,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step348020 : Forces 13 101 13 [3,5,0,1,0,7,11,9,10,12,4,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step251602 : Forces 13 101 12 [3,5,0,1,0,7,11,9,10,0,4,2] [] Required := by
  refine splitGap ?_ step348017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348018⟩, True.intro⟩, step348019⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step348020⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251603 : Forces 13 101 12 [3,5,0,1,0,7,0,9,10,11,4,2] [] Required := by
  refine priced 10002 [(323,p 0x1524e622414834618828c2),(645,p 0x1324e61e39482c418820c2),(322,p 0x1120e61a314824418820c2)] ?_
  decide +kernel

theorem step164503 : Forces 13 101 11 [3,5,0,1,0,7,0,9,10,0,4,2] [] Required := by
  refine splitGap ?_ step251599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251600⟩, True.intro⟩, step251601⟩, True.intro⟩, step251602⟩, True.intro⟩, True.intro⟩, step251603⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251604 : Forces 13 101 12 [3,5,0,1,0,7,0,9,0,10,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step251605 : Forces 13 101 12 [3,5,11,1,0,7,0,9,0,10,4,2] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step251606 : Forces 13 101 12 [3,5,0,1,11,7,0,9,0,10,4,2] [] Required := by
  refine priced 10 [(1,p 0x64c4a0990730839441c834518828c2),(1,p 0x94a439ce)] ?_
  decide +kernel

theorem step348021 : Forces 13 101 13 [3,5,0,1,0,7,11,9,0,10,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step348022 : Forces 13 101 13 [3,5,12,1,0,7,11,9,0,10,4,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step348023 : Forces 13 101 13 [3,5,0,1,12,7,11,9,0,10,4,2] [] Required := by
  refine collision 3 6 6 8 20 ?_
  decide +kernel

theorem step348024 : Forces 13 101 13 [3,5,0,1,0,7,11,9,12,10,4,2] [] Required := by
  refine priced 7 [(1,p 0x1e39482c418820c2)] ?_
  decide +kernel

theorem step251607 : Forces 13 101 12 [3,5,0,1,0,7,11,9,0,10,4,2] [] Required := by
  refine splitGap ?_ step348021 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348022⟩, True.intro⟩, step348023⟩, True.intro⟩, True.intro⟩, True.intro⟩, step348024⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251608 : Forces 13 101 12 [3,5,0,1,0,7,0,9,11,10,4,2] [] Required := by
  refine priced 10001 [(417,p 0x1324e61e394834518828c2),(833,p 0x1324e61e39482c418820c2)] ?_
  decide +kernel

theorem step164504 : Forces 13 101 11 [3,5,0,1,0,7,0,9,0,10,4,2] [] Required := by
  refine splitGap ?_ step251604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251605⟩, True.intro⟩, step251606⟩, True.intro⟩, step251607⟩, True.intro⟩, step251608⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98466 : Forces 13 101 10 [3,5,0,1,0,7,0,9,0,0,4,2] [] Required := by
  refine splitGap ?_ step164499 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164500⟩, True.intro⟩, step164501⟩, True.intro⟩, step164502⟩, True.intro⟩, step164503⟩, step164504⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164505 : Forces 13 101 11 [3,5,0,1,0,7,0,0,9,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step164506 : Forces 13 101 11 [3,5,10,1,0,7,0,0,9,0,4,2] [] Required := by
  refine priced 7 [(1,p 0xc98a4954c939878c520528c2944)] ?_
  decide +kernel

theorem step164507 : Forces 13 101 11 [3,5,0,1,10,7,0,0,9,0,4,2] [] Required := by
  refine priced 10005 [(625,p 0x19314932992730839441c834618828c2),(313,p 0x19314932990730739439c834518828c2),(625,p 0x294a2239ce),(937,p 0xa52839ce)] ?_
  decide +kernel

theorem step251609 : Forces 13 101 12 [3,5,0,1,0,7,10,0,9,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step251610 : Forces 13 101 12 [3,5,11,1,0,7,10,0,9,0,4,2] [] Required := by
  refine collision 1 4 5 7 17 ?_
  decide +kernel

theorem step251611 : Forces 13 101 12 [3,5,0,1,11,7,10,0,9,0,4,2] [] Required := by
  refine priced 10002 [(417,p 0xc98a4992907128308414420834518828c2),(833,p 0x32629254941c420c2c418820c2)] ?_
  decide +kernel

theorem step348025 : Forces 13 101 13 [3,5,0,1,0,7,10,11,9,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step348026 : Forces 13 101 13 [3,5,12,1,0,7,10,11,9,0,4,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step348027 : Forces 13 101 13 [3,5,0,1,12,7,10,11,9,0,4,2] [] Required := by
  refine collision 3 6 7 9 20 ?_
  decide +kernel

theorem step348028 : Forces 13 101 13 [3,5,0,1,0,7,10,11,9,12,4,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step251612 : Forces 13 101 12 [3,5,0,1,0,7,10,11,9,0,4,2] [] Required := by
  refine splitGap ?_ step348025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348026⟩, True.intro⟩, step348027⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step348028⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251613 : Forces 13 101 12 [3,5,0,1,0,7,10,0,9,11,4,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step164508 : Forces 13 101 11 [3,5,0,1,0,7,10,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step251609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251610⟩, True.intro⟩, step251611⟩, True.intro⟩, True.intro⟩, step251612⟩, True.intro⟩, step251613⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251614 : Forces 13 101 12 [3,5,0,1,0,7,0,10,9,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step251615 : Forces 13 101 12 [3,5,11,1,0,7,0,10,9,0,4,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step251616 : Forces 13 101 12 [3,5,0,1,11,7,0,10,9,0,4,2] [] Required := by
  refine collision 3 6 7 9 19 ?_
  decide +kernel

theorem step348029 : Forces 13 101 13 [3,5,0,1,0,7,11,10,9,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step348030 : Forces 13 101 13 [3,5,12,1,0,7,11,10,9,0,4,2] [] Required := by
  refine collision 0 4 6 8 21 ?_
  decide +kernel

theorem step348031 : Forces 13 101 13 [3,5,0,1,12,7,11,10,9,0,4,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step348032 : Forces 13 101 13 [3,5,0,1,0,7,11,10,9,12,4,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step251617 : Forces 13 101 12 [3,5,0,1,0,7,11,10,9,0,4,2] [] Required := by
  refine splitGap ?_ step348029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348030⟩, True.intro⟩, step348031⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step348032⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251618 : Forces 13 101 12 [3,5,0,1,0,7,0,10,9,11,4,2] [] Required := by
  refine priced 10002 [(323,p 0x1524e622414834618828c2),(645,p 0x1324e61e39482c418820c2),(322,p 0x1120e61a314824418820c2)] ?_
  decide +kernel

theorem step164509 : Forces 13 101 11 [3,5,0,1,0,7,0,10,9,0,4,2] [] Required := by
  refine splitGap ?_ step251614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251615⟩, True.intro⟩, step251616⟩, True.intro⟩, step251617⟩, True.intro⟩, True.intro⟩, step251618⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164510 : Forces 13 101 11 [3,5,0,1,0,7,0,0,9,10,4,2] [] Required := by
  refine priced 10003 [(714,p 0x65320e61e39482c518820c2),(715,p 0x55320e61e394824418820c2)] ?_
  decide +kernel

theorem step98467 : Forces 13 101 10 [3,5,0,1,0,7,0,0,9,0,4,2] [] Required := by
  refine splitGap ?_ step164505 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164506⟩, True.intro⟩, step164507⟩, True.intro⟩, step164508⟩, step164509⟩, True.intro⟩, step164510⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164511 : Forces 13 101 11 [3,5,0,1,0,7,0,0,0,9,4,2] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step164512 : Forces 13 101 11 [3,5,10,1,0,7,0,0,0,9,4,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step164513 : Forces 13 101 11 [3,5,0,1,10,7,0,0,0,9,4,2] [] Required := by
  refine priced 10002 [(667,p 0xcb2a92730839441c834618830c2),(333,p 0xcaa890730739439c824418820c2),(333,p 0x2a89e39cc)] ?_
  decide +kernel

theorem step251619 : Forces 13 101 12 [3,5,0,1,0,7,10,0,0,9,4,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step251620 : Forces 13 101 12 [3,5,11,1,0,7,10,0,0,9,4,2] [] Required := by
  refine collision 1 4 5 7 17 ?_
  decide +kernel

theorem step251621 : Forces 13 101 12 [3,5,0,1,11,7,10,0,0,9,4,2] [] Required := by
  refine priced 10002 [(1667,p 0x194c941c420c24418820c2),(1666,p 0x4210)] ?_
  decide +kernel

theorem step348033 : Forces 13 101 13 [3,5,0,1,0,7,10,11,0,9,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step348034 : Forces 13 101 13 [3,5,12,1,0,7,10,11,0,9,4,2] [] Required := by
  refine collision 2 4 9 11 13 ?_
  decide +kernel

theorem step348035 : Forces 13 101 13 [3,5,0,1,12,7,10,11,0,9,4,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step348036 : Forces 13 101 13 [3,5,0,1,0,7,10,11,12,9,4,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step251622 : Forces 13 101 12 [3,5,0,1,0,7,10,11,0,9,4,2] [] Required := by
  refine splitGap ?_ step348033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348034⟩, True.intro⟩, step348035⟩, True.intro⟩, True.intro⟩, True.intro⟩, step348036⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251623 : Forces 13 101 12 [3,5,0,1,0,7,10,0,11,9,4,2] [] Required := by
  refine priced 7 [(1,p 0x2a4a0e21061e39482c418820c2)] ?_
  decide +kernel

theorem step164514 : Forces 13 101 11 [3,5,0,1,0,7,10,0,0,9,4,2] [] Required := by
  refine splitGap ?_ step251619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251620⟩, True.intro⟩, step251621⟩, True.intro⟩, True.intro⟩, step251622⟩, step251623⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251624 : Forces 13 101 12 [3,5,0,1,0,7,0,10,0,9,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step251625 : Forces 13 101 12 [3,5,11,1,0,7,0,10,0,9,4,2] [] Required := by
  refine priced 10002 [(327,p 0x64c4a0992731118a40c51862882942),(65,p 0xc96941320e61a2948),(850,p 0xa92941120e61a2948),(1830,p 0x992940839c314a)] ?_
  decide +kernel

theorem step251626 : Forces 13 101 12 [3,5,0,1,11,7,0,10,0,9,4,2] [] Required := by
  refine priced 10 [(1,p 0x64c4a0990730839441c834518828c2),(1,p 0x94a439ce)] ?_
  decide +kernel

theorem step348037 : Forces 13 101 13 [3,5,0,1,0,7,11,10,0,9,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step348038 : Forces 13 101 13 [3,5,12,1,0,7,11,10,0,9,4,2] [] Required := by
  refine collision 2 4 9 11 13 ?_
  decide +kernel

theorem step348039 : Forces 13 101 13 [3,5,0,1,12,7,11,10,0,9,4,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step348040 : Forces 13 101 13 [3,5,0,1,0,7,11,10,12,9,4,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step251627 : Forces 13 101 12 [3,5,0,1,0,7,11,10,0,9,4,2] [] Required := by
  refine splitGap ?_ step348037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348038⟩, True.intro⟩, step348039⟩, True.intro⟩, True.intro⟩, True.intro⟩, step348040⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251628 : Forces 13 101 12 [3,5,0,1,0,7,0,10,11,9,4,2] [] Required := by
  refine priced 10001 [(417,p 0x1324e61e394834518828c2),(833,p 0x1324e61e39482c418820c2)] ?_
  decide +kernel

theorem step164515 : Forces 13 101 11 [3,5,0,1,0,7,0,10,0,9,4,2] [] Required := by
  refine splitGap ?_ step251624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251625⟩, True.intro⟩, step251626⟩, True.intro⟩, step251627⟩, True.intro⟩, step251628⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164516 : Forces 13 101 11 [3,5,0,1,0,7,0,0,10,9,4,2] [] Required := by
  refine priced 10003 [(714,p 0x65320e61e39482c518820c2),(715,p 0x55320e61e394824418820c2)] ?_
  decide +kernel

theorem step98468 : Forces 13 101 10 [3,5,0,1,0,7,0,0,0,9,4,2] [] Required := by
  refine splitGap ?_ step164511 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164512⟩, True.intro⟩, step164513⟩, True.intro⟩, step164514⟩, step164515⟩, step164516⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48159 : Forces 13 101 9 [3,5,0,1,0,7,0,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step98462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98463⟩, True.intro⟩, step98464⟩, True.intro⟩, step98465⟩, step98466⟩, step98467⟩, step98468⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21045 : Forces 13 101 8 [3,5,0,1,0,7,0,0,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step48159
  decide +kernel

end Pure13L101
