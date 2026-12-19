import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step3608 : Forces 13 101 6 [3,0,1,0,0,4,0,0,0,0,0,2] [5] Required := by
  refine priced 18 [(1,p 0x32cb2ca649cc44f1483162882),(1,p 0x32cb29a641cc3cd1083122082),(1,p 0xcb29a688e730d14840e1882)] ?_
  decide +kernel

theorem step3609 : Forces 13 101 6 [3,5,1,0,0,4,0,0,0,0,0,2] [] Required := by
  refine priced 10002 [(312,p 0x1965965528e62278e41862083102),(157,p 0x1965965524e62268c41862083102),(312,p 0x196554d120e61e48841842082102),(469,p 0x196554d11ce61a48841842082102),(313,p 0x6555533c73986922106),(1249,p 0x1955344739c294a)] ?_
  decide +kernel

theorem step3610 : Forces 13 101 6 [3,0,1,5,0,4,0,0,0,0,0,2] [] Required := by
  refine priced 10003 [(198,p 0x196596592ce622414820a31a3082),(39,p 0x1965965724e61e39481ca3162882),(237,p 0x196595d520e61e314818a3162882),(40,p 0x196595d320e61e314818a3122082),(277,p 0x196594d320e61e314814a3122082),(39,p 0x196594d320e61a314814a3122082),(296,p 0x196554d120e61a294814a3122082),(317,p 0xcb2aa6890730d14a4122082)] ?_
  decide +kernel

theorem step3611 : Forces 13 101 6 [3,0,1,0,5,4,0,0,0,0,0,2] [] Required := by
  refine priced 10002 [(667,p 0x1965965524e612728f1c831a3082),(166,p 0x1965955120e610728b14830e1882),(167,p 0x196554d11ce60e1882),(500,p 0x6594d11ce70e1882)] ?_
  decide +kernel

theorem step3612 : Forces 13 101 6 [3,0,1,0,0,4,5,0,0,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x196594c941c4a0c3cd1883122082),(1,p 0x196554c841c420c3c910830e1882)] ?_
  decide +kernel

theorem step3613 : Forces 13 101 6 [3,0,1,0,0,4,0,5,0,0,0,2] [] Required := by
  refine priced 10001 [(278,p 0x1965931282649cc44d18831a3082),(555,p 0x1965931282649cc44d1883162082),(834,p 0x1965325282241cc34910830e1882)] ?_
  decide +kernel

theorem step3614 : Forces 13 101 6 [3,0,1,0,0,4,0,0,5,0,0,2] [] Required := by
  refine priced 10000 [(357,p 0x1964c524cae51cc4cf1c831a3082),(357,p 0x1964c524aa649cc3cd1883122082),(357,p 0x195ca5249a239cc34910830e1882),(715,p 0x195ca52499e39cc34910830e1882)] ?_
  decide +kernel

theorem step3615 : Forces 13 101 6 [3,0,1,0,0,4,0,0,0,5,0,2] [] Required := by
  refine priced 10000 [(310,p 0x19316a32caa51cc44f18831a3082),(44,p 0x19316a32caa51cc44f1883162882),(177,p 0x19316a32caa49cc44d1883122082),(265,p 0x19316a32ba241cc44d1883122082),(974,p 0x19316a2a8a239cc34910830e1882)] ?_
  decide +kernel

theorem step9421 : Forces 13 101 7 [3,0,1,0,0,4,0,0,0,0,5,2] [6] Required := by
  refine priced 18 [(1,p 0xcb2ca649cc44f1483162882),(1,p 0xcb29a641cc3cd1083122082),(1,p 0x329a688e730d14840e1882)] ?_
  decide +kernel

theorem step9422 : Forces 13 101 7 [3,6,1,0,0,4,0,0,0,0,5,2] [] Required := by
  refine collision 1 3 10 12 7 ?_
  decide +kernel

theorem step9423 : Forces 13 101 7 [3,0,1,6,0,4,0,0,0,0,5,2] [] Required := by
  refine collision 2 4 10 12 7 ?_
  decide +kernel

theorem step9424 : Forces 13 101 7 [3,0,1,0,6,4,0,0,0,0,5,2] [] Required := by
  refine priced 9999 [(500,p 0x65965524e612728f1c831a3082),(333,p 0x65965324e610728d1883162082),(667,p 0x65344f1ce60e1882)] ?_
  decide +kernel

theorem step9425 : Forces 13 101 7 [3,0,1,0,0,4,6,0,0,0,5,2] [] Required := by
  refine priced 10000 [(340,p 0x65954941c4a0c44d1883122082),(272,p 0x6594c941c4a0c3cd1883122082),(238,p 0x6594c941c420c3cd1883122082),(272,p 0x6594c941c420c3cb1483122082),(715,p 0x6554c841c420c3c910830e1882),(68,p 0x2a9a6420e34910830e1882),(34,p 0x26421018a50e1882)] ?_
  decide +kernel

theorem step9426 : Forces 13 101 7 [3,0,1,0,0,4,0,6,0,0,5,2] [] Required := by
  refine priced 10001 [(278,p 0x65931282649cc44d18831a3082),(555,p 0x65931282649cc44d1883162082),(834,p 0x65325282241cc34910830e1882)] ?_
  decide +kernel

theorem step9427 : Forces 13 101 7 [3,0,1,0,0,4,0,0,6,0,5,2] [] Required := by
  refine priced 10000 [(238,p 0x64c524ca649cc44d1883122082),(952,p 0x64c524aa649cc3cd1883122082),(239,p 0x5ca52499e39cc34910830e1882),(476,p 0xa52889e39cc18a50e1882)] ?_
  decide +kernel

theorem step9428 : Forces 13 101 7 [3,0,1,0,0,4,0,0,0,6,5,2] [] Required := by
  refine priced 10000 [(294,p 0x32ca641cc44d1883122082),(294,p 0x32ba241cc44d1883122082),(294,p 0x32aa241cc3cd1483122082),(294,p 0x32aa241cc3cd14830e1882),(589,p 0x2a8a241cc34910830e1882),(294,p 0x2a8a239cc34910830e1882)] ?_
  decide +kernel

theorem step3616 : Forces 13 101 6 [3,0,1,0,0,4,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step9421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step9422⟩, True.intro⟩, step9423⟩, step9424⟩, True.intro⟩, step9425⟩, step9426⟩, step9427⟩, step9428⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1166 : Forces 13 101 5 [3,0,1,0,0,4,0,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step3608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step3609⟩, True.intro⟩, step3610⟩, step3611⟩, True.intro⟩, step3612⟩, step3613⟩, step3614⟩, step3615⟩, step3616⟩, True.intro⟩
  decide +kernel

theorem step1167 : Forces 13 101 5 [3,0,1,0,0,0,4,0,0,0,0,2] [] Required := by
  refine priced 5 [(1,p 0x32cae99283913cb1483121882)] ?_
  decide +kernel

theorem step1168 : Forces 13 101 5 [3,0,1,0,0,0,0,4,0,0,0,2] [] Required := by
  refine priced 10003 [(27,p 0x32cb262506574d120831a3082),(595,p 0x32cb2625055344d1883162882),(108,p 0x32cb25a504d144d1883162882),(108,p 0x32caa4a504d13cb1483122082),(81,p 0x32ca64a504513cb14830e1882),(567,p 0x32ca64a5044f34910830e1882),(217,p 0x32ba64a5044f34910830e1882)] ?_
  decide +kernel

theorem step3617 : Forces 13 101 6 [3,0,1,0,0,0,0,0,4,0,0,2] [5] Required := by
  refine priced 18 [(1,p 0x32c98a4994d344f1483162882),(1,p 0x32c98a4934d13cd1083122082),(1,p 0x3262944d13cd14840e1882)] ?_
  decide +kernel

theorem step3618 : Forces 13 101 6 [3,5,1,0,0,0,0,0,4,0,0,2] [] Required := by
  refine priced 10000 [(769,p 0x1964c524aa699e68a41852082902),(385,p 0x1964c524aa699e58a41842082102),(384,p 0x65529492679e6922106),(1154,p 0x19294a2279a294a)] ?_
  decide +kernel

theorem step3619 : Forces 13 101 6 [3,0,1,5,0,0,0,0,4,0,0,2] [] Required := by
  refine priced 5001 [(9,p 0x1964c524ca699e394818a3162882),(262,p 0x1964c524aa699e394818a3162882),(9,p 0x1964c524aa699a314818a3162882),(27,p 0x1964c524aa699a314814a3162882),(379,p 0x1964c524aa699a314814a3122082),(18,p 0x1964c5249a6796294814a3122082),(9,p 0x1964c5249a6696294814a3122082),(18,p 0x64a5289a6696294814a3122082)] ?_
  decide +kernel

theorem step3620 : Forces 13 101 6 [3,0,1,0,5,0,0,0,4,0,0,2] [] Required := by
  refine priced 9999 [(238,p 0x1964c524cae992628f1c831a3082),(286,p 0x1964c524caa992628d1883162882),(95,p 0x1964c524ba6990628d1883162882),(571,p 0x1964c5249a678e628b1483121882),(334,p 0xc94a5113cd18c50e1882),(95,p 0x62d61ce70e1882)] ?_
  decide +kernel

theorem step3621 : Forces 13 101 6 [3,0,1,0,0,5,0,0,4,0,0,2] [] Required := by
  refine priced 16 [(2,p 0x1964c524aa649cc3cd1883122082),(1,p 0x1954a52499e39cc18a50e1882)] ?_
  decide +kernel

theorem step3622 : Forces 13 101 6 [3,0,1,0,0,0,5,0,4,0,0,2] [] Required := by
  refine priced 10000 [(300,p 0x1964c524c9683934cf1c831a2882),(773,p 0x1964c52499283933cb1483122082),(215,p 0x1964c524992838f3cb1483122082),(85,p 0x1964c524992838f3c910830e1882),(258,p 0x19294a10840d14a50e1882),(343,p 0xb5ac294a)] ?_
  decide +kernel

theorem step3623 : Forces 13 101 6 [3,0,1,0,0,0,0,5,4,0,0,2] [] Required := by
  refine priced 10004 [(902,p 0x1964c524629055344d1883162882),(82,p 0x1964c52462904d344b1483122082),(82,p 0xcae52924d134910830e1882),(164,p 0x62d644f2c910830e1882),(163,p 0x62d63cd14a50e1882),(164,p 0x18b58f18c60e1882)] ?_
  decide +kernel

theorem step3624 : Forces 13 101 6 [3,0,1,0,0,0,0,0,4,5,0,2] [] Required := by
  refine priced 10003 [(179,p 0x19316a18b49955544f18831a3082),(178,p 0x19316a18b4955533cd1883162882),(536,p 0x19316a18b4954d13cb1483122082),(536,p 0x19316a18b4954cf3cb14830e1882),(178,p 0xc98b5133cf34910830e1882),(179,p 0x62d644f3cd10840e1882)] ?_
  decide +kernel

theorem step9429 : Forces 13 101 7 [3,0,1,0,0,0,0,0,4,0,5,2] [6] Required := by
  refine priced 18 [(1,p 0xc98a4994d344f1483162882),(1,p 0xc98a4934d13cd1083122082),(1,p 0x62944d13cd14840e1882)] ?_
  decide +kernel

theorem step9430 : Forces 13 101 7 [3,6,1,0,0,0,0,0,4,0,5,2] [] Required := by
  refine collision 1 3 10 12 7 ?_
  decide +kernel

theorem step9431 : Forces 13 101 7 [3,0,1,6,0,0,0,0,4,0,5,2] [] Required := by
  refine collision 2 4 10 12 7 ?_
  decide +kernel

theorem step9432 : Forces 13 101 7 [3,0,1,0,6,0,0,0,4,0,5,2] [] Required := by
  refine priced 10003 [(307,p 0x64c524cae992628f1c831a3082),(289,p 0x64c524caa990628d1883162882),(72,p 0x64c5249a688e628b1483121882),(433,p 0x64c5249a678e628b1483121882),(72,p 0x64c5249a678e628b14830e1882),(271,p 0x14a5113cd18c50e1882),(181,p 0x44f18c60e1882)] ?_
  decide +kernel

theorem step9433 : Forces 13 101 7 [3,0,1,0,0,6,0,0,4,0,5,2] [] Required := by
  refine priced 10000 [(78,p 0x64c524ca649cc44d1883162882),(1094,p 0x64c524aa649cc3cd1883122082),(156,p 0x64c5249a239cc3c910830e1882),(78,p 0x5ca52499e39cc34910830e1882),(469,p 0xa52899e39cc18a50e1882)] ?_
  decide +kernel

theorem step9434 : Forces 13 101 7 [3,0,1,0,0,0,6,0,4,0,5,2] [] Required := by
  refine priced 10001 [(238,p 0x64c524c9683934cf1c83162882),(119,p 0x64c524992839344d1883122082),(119,p 0x64c52499283933cb1483122082),(417,p 0x64c52499283913cb1483122082),(476,p 0x64c52499283913cb1483121882),(119,p 0x64b52499283913cb1483121882),(298,p 0x10840d14a50e1882)] ?_
  decide +kernel

theorem step9435 : Forces 13 101 7 [3,0,1,0,0,0,0,6,4,0,5,2] [] Required := by
  refine priced 10000 [(887,p 0x64c524629055344d1883162882),(161,p 0x64c52452904d334b1483122082),(81,p 0x4cf34910830e1882),(121,p 0x4cf18a50e1882),(81,p 0x44f14a50e1882)] ?_
  decide +kernel

theorem step9436 : Forces 13 101 7 [3,0,1,0,0,0,0,0,4,6,5,2] [] Required := by
  refine priced 18 [(1,p 0x194d344f1483162882),(1,p 0x134d13cd1083122082),(1,p 0x4d13cd14840e1882)] ?_
  decide +kernel

theorem step3625 : Forces 13 101 6 [3,0,1,0,0,0,0,0,4,0,5,2] [] Required := by
  refine splitGap ?_ step9429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step9430⟩, True.intro⟩, step9431⟩, step9432⟩, step9433⟩, step9434⟩, step9435⟩, True.intro⟩, step9436⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1169 : Forces 13 101 5 [3,0,1,0,0,0,0,0,4,0,0,2] [] Required := by
  refine splitGap ?_ step3617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step3618⟩, True.intro⟩, step3619⟩, step3620⟩, step3621⟩, step3622⟩, step3623⟩, True.intro⟩, step3624⟩, step3625⟩, True.intro⟩
  decide +kernel

theorem step1170 : Forces 13 101 5 [3,0,1,0,0,0,0,0,0,4,0,2] [] Required := by
  refine priced 40 [(2,p 0x3262d465955344f1883162882),(1,p 0x3262d465955144d1883162882),(4,p 0x3262d455144f34910830e1882)] ?_
  decide +kernel

theorem step3626 : Forces 13 101 6 [3,0,1,0,0,0,0,0,0,0,4,2] [5] Required := by
  refine priced 18 [(1,p 0x196594d344f1483162882),(1,p 0x196534d13cd1083122082),(1,p 0x6534d13cd14840e1882)] ?_
  decide +kernel

theorem step3627 : Forces 13 101 6 [3,5,1,0,0,0,0,0,0,0,4,2] [] Required := by
  refine collision 1 3 10 12 6 ?_
  decide +kernel

theorem step3628 : Forces 13 101 6 [3,0,1,5,0,0,0,0,0,0,4,2] [] Required := by
  refine collision 2 4 10 12 6 ?_
  decide +kernel

theorem step20935 : Forces 13 101 8 [3,0,1,0,5,0,0,0,0,0,4,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca6990628f1483162882),(1,p 0xcb29a688e628d1083122082),(1,p 0x329a689e318a14840e1882)] ?_
  decide +kernel

theorem step20936 : Forces 13 101 8 [3,7,1,0,5,0,0,0,0,0,4,2] [] Required := by
  refine priced 9999 [(357,p 0x6596534c831468c41852082902),(357,p 0x65955344831468c41852082902),(357,p 0x6594d344731458a41842082102),(358,p 0x194d344f18c5122106),(1071,p 0xaa689e318c)] ?_
  decide +kernel

theorem step20937 : Forces 13 101 8 [3,0,1,7,5,0,0,0,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x32cb29a6418a1cc4162882),(1,p 0x32ca69a2398a18c4122082),(1,p 0x194d344f18c50e1882)] ?_
  decide +kernel

theorem step48002 : Forces 13 101 9 [3,0,1,0,5,7,0,0,0,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x65965324e610728f1483162882),(1,p 0x6594d320e60e728d1083122082),(1,p 0xca69a239cc14840e1882)] ?_
  decide +kernel

theorem step48003 : Forces 13 101 9 [3,8,1,0,5,7,0,0,0,0,4,2] [] Required := by
  refine collision 0 3 4 6 12 ?_
  decide +kernel

theorem step48004 : Forces 13 101 9 [3,0,1,8,5,7,0,0,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x196594c939841ca1ce4162882),(1,p 0xcb29a641cc1ce5122082),(1,p 0x6534d11ce60e1882)] ?_
  decide +kernel

theorem step48005 : Forces 13 101 9 [3,0,1,0,5,7,8,0,0,0,4,2] [] Required := by
  refine priced 10001 [(366,p 0x32cb2520e250612828f1c831a3082),(610,p 0x19653250710830b14830e1882),(487,p 0x19553210710830b14830e1882),(122,p 0xca6890838b14830e1882),(366,p 0x55321080e1882)] ?_
  decide +kernel

theorem step48006 : Forces 13 101 9 [3,0,1,0,5,7,0,8,0,0,4,2] [] Required := by
  refine priced 10000 [(833,p 0x32c98941324e610728d1883162882),(834,p 0x3299294111ce60e728910830e1882)] ?_
  decide +kernel

theorem step48007 : Forces 13 101 9 [3,0,1,0,5,7,0,0,8,0,4,2] [] Required := by
  refine priced 10002 [(429,p 0x32629265524e612728f1c831a2882),(246,p 0x32629265324e612728d1883162882),(61,p 0x3262924d320e60e728b14830e1882),(430,p 0x3262924d11ce60e728b14830e1882),(552,p 0x14a5111ce70e1882)] ?_
  decide +kernel

theorem step48008 : Forces 13 101 9 [3,0,1,0,5,7,0,0,0,8,4,2] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step20938 : Forces 13 101 8 [3,0,1,0,5,7,0,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step48002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step48003⟩, True.intro⟩, step48004⟩, True.intro⟩, True.intro⟩, step48005⟩, step48006⟩, step48007⟩, step48008⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48009 : Forces 13 101 9 [3,0,1,0,5,0,7,0,0,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f1483162882),(1,p 0x6594c941c88e628d1083122082),(1,p 0x194d321071e318a14840e1882)] ?_
  decide +kernel

theorem step48010 : Forces 13 101 9 [3,8,1,0,5,0,7,0,0,0,4,2] [] Required := by
  refine priced 9997 [(588,p 0x32caa4a0e44831468c41852082902),(588,p 0x32ca64a0e44731458a41852082102),(2353,p 0x154c8420318c)] ?_
  decide +kernel

theorem step48011 : Forces 13 101 9 [3,0,1,8,5,0,7,0,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x19659250726418a1cc4162882),(1,p 0x19653250722398a18c4122082),(1,p 0xca6990838f18c50e1882)] ?_
  decide +kernel

theorem step48012 : Forces 13 101 9 [3,0,1,0,5,8,7,0,0,0,4,2] [] Required := by
  refine priced 10006 [(556,p 0x32cb2520e250612828f1c831a3082),(1111,p 0xcaa990838910830e1882)] ?_
  decide +kernel

theorem step98243 : Forces 13 101 10 [3,0,1,0,5,0,7,8,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step251176 : Forces 13 101 12 [3,9,1,0,5,0,7,8,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step251177 : Forces 13 101 12 [3,9,1,11,5,0,7,8,0,0,4,2] [] Required := by
  refine collision 0 2 2 4 12 ?_
  decide +kernel

theorem step251178 : Forces 13 101 12 [3,9,1,0,5,11,7,8,0,0,4,2] [] Required := by
  refine priced 4 [(1,p 0xcaa4a502527162906)] ?_
  decide +kernel

theorem step431756 : Forces 13 101 15 [3,9,1,0,5,0,7,8,11,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step431757 : Forces 13 101 15 [3,9,1,14,5,0,7,8,11,0,4,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step431758 : Forces 13 101 15 [3,9,1,0,5,14,7,8,11,0,4,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step431759 : Forces 13 101 15 [3,9,1,0,5,0,7,8,11,14,4,2] [] Required := by
  refine priced 10 [(1,p 0x4c831468c41852082902),(1,p 0x318c)] ?_
  decide +kernel

theorem step403219 : Forces 13 101 14 [3,9,1,0,5,0,7,8,11,0,4,2] [] Required := by
  refine splitGap ?_ step431756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step431757⟩, True.intro⟩, step431758⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431759⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347836 : Forces 13 101 13 [3,9,1,0,5,0,7,8,11,0,4,2] [] Required := by
  refine advance 0 3 ?_ step403219
  decide +kernel

theorem step251179 : Forces 13 101 12 [3,9,1,0,5,0,7,8,11,0,4,2] [] Required := by
  refine advance 0 2 ?_ step347836
  decide +kernel

theorem step251180 : Forces 13 101 12 [3,9,1,0,5,0,7,8,0,11,4,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step164241 : Forces 13 101 11 [3,9,1,0,5,0,7,8,0,0,4,2] [] Required := by
  refine splitGap ?_ step251176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step251177⟩, True.intro⟩, step251178⟩, True.intro⟩, True.intro⟩, step251179⟩, step251180⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98244 : Forces 13 101 10 [3,9,1,0,5,0,7,8,0,0,4,2] [] Required := by
  refine advance 1 3 ?_ step164241
  decide +kernel

theorem step98245 : Forces 13 101 10 [3,0,1,9,5,0,7,8,0,0,4,2] [] Required := by
  refine collision 2 5 6 8 15 ?_
  decide +kernel

theorem step98246 : Forces 13 101 10 [3,0,1,0,5,9,7,8,0,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x659252812938b1483122082),(1,p 0x655252812938b14830e1882)] ?_
  decide +kernel

theorem step98247 : Forces 13 101 10 [3,0,1,0,5,0,7,8,9,0,4,2] [] Required := by
  refine priced 9998 [(556,p 0x19314918a40c51c992628f1c831a2882),(277,p 0x19314918a40c51c992628d1883162882)] ?_
  decide +kernel

theorem step98248 : Forces 13 101 10 [3,0,1,0,5,0,7,8,0,9,4,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step48013 : Forces 13 101 9 [3,0,1,0,5,0,7,8,0,0,4,2] [] Required := by
  refine splitGap ?_ step98243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step98244⟩, True.intro⟩, step98245⟩, True.intro⟩, step98246⟩, True.intro⟩, True.intro⟩, step98247⟩, step98248⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98249 : Forces 13 101 10 [3,0,1,0,5,0,7,0,8,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step251181 : Forces 13 101 12 [3,9,1,0,5,0,7,0,8,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step251182 : Forces 13 101 12 [3,9,1,11,5,0,7,0,8,0,4,2] [] Required := by
  refine collision 0 2 2 4 12 ?_
  decide +kernel

theorem step431760 : Forces 13 101 15 [3,9,1,0,5,11,7,0,8,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step431761 : Forces 13 101 15 [3,9,1,14,5,11,7,0,8,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step444375 : Forces 13 101 16 [3,9,1,0,5,11,7,14,8,0,4,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444376 : Forces 13 101 16 [3,9,1,15,5,11,7,14,8,0,4,2] [] Required := by
  refine collision 2 5 6 8 21 ?_
  decide +kernel

theorem step444377 : Forces 13 101 16 [3,9,1,0,5,11,7,14,8,15,4,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step431762 : Forces 13 101 15 [3,9,1,0,5,11,7,14,8,0,4,2] [] Required := by
  refine splitGap ?_ step444375 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444376⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444377⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step431763 : Forces 13 101 15 [3,9,1,0,5,11,7,0,8,14,4,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step403220 : Forces 13 101 14 [3,9,1,0,5,11,7,0,8,0,4,2] [] Required := by
  refine splitGap ?_ step431760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step431761⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431762⟩, True.intro⟩, step431763⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347837 : Forces 13 101 13 [3,9,1,0,5,11,7,0,8,0,4,2] [] Required := by
  refine advance 0 3 ?_ step403220
  decide +kernel

theorem step251183 : Forces 13 101 12 [3,9,1,0,5,11,7,0,8,0,4,2] [] Required := by
  refine advance 0 2 ?_ step347837
  decide +kernel

theorem step431764 : Forces 13 101 15 [3,9,1,0,5,0,7,11,8,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step431765 : Forces 13 101 15 [3,9,1,14,5,0,7,11,8,0,4,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step431766 : Forces 13 101 15 [3,9,1,0,5,14,7,11,8,0,4,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step431767 : Forces 13 101 15 [3,9,1,0,5,0,7,11,8,14,4,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step403221 : Forces 13 101 14 [3,9,1,0,5,0,7,11,8,0,4,2] [] Required := by
  refine splitGap ?_ step431764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step431765⟩, True.intro⟩, step431766⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431767⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347838 : Forces 13 101 13 [3,9,1,0,5,0,7,11,8,0,4,2] [] Required := by
  refine advance 0 3 ?_ step403221
  decide +kernel

theorem step251184 : Forces 13 101 12 [3,9,1,0,5,0,7,11,8,0,4,2] [] Required := by
  refine advance 0 2 ?_ step347838
  decide +kernel

theorem step251185 : Forces 13 101 12 [3,9,1,0,5,0,7,0,8,11,4,2] [] Required := by
  refine priced 10 [(1,p 0x264a0e44731458a41842082102),(1,p 0x99283911cc5162906)] ?_
  decide +kernel

theorem step164242 : Forces 13 101 11 [3,9,1,0,5,0,7,0,8,0,4,2] [] Required := by
  refine splitGap ?_ step251181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step251182⟩, True.intro⟩, step251183⟩, True.intro⟩, step251184⟩, True.intro⟩, step251185⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98250 : Forces 13 101 10 [3,9,1,0,5,0,7,0,8,0,4,2] [] Required := by
  refine advance 1 3 ?_ step164242
  decide +kernel

theorem step98251 : Forces 13 101 10 [3,0,1,9,5,0,7,0,8,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xc98a499250726418a1cc4162882),(1,p 0xc98a493250722398a18c4122082),(1,p 0xc528990838f18c50e1882)] ?_
  decide +kernel

theorem step98252 : Forces 13 101 10 [3,0,1,0,5,9,7,0,8,0,4,2] [] Required := by
  refine priced 10005 [(455,p 0x19314932520e250612828f1c831a2882),(454,p 0xc98a493250710830b1483121882),(455,p 0xc98a493250710830b14830e1882)] ?_
  decide +kernel

theorem step98253 : Forces 13 101 10 [3,0,1,0,5,0,7,9,8,0,4,2] [] Required := by
  refine priced 9998 [(556,p 0x19314918a40c51c992628f1c831a2882),(277,p 0x19314918a40c51c992628d1883162882)] ?_
  decide +kernel

theorem step98254 : Forces 13 101 10 [3,0,1,0,5,0,7,0,8,9,4,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step48014 : Forces 13 101 9 [3,0,1,0,5,0,7,0,8,0,4,2] [] Required := by
  refine splitGap ?_ step98249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step98250⟩, True.intro⟩, step98251⟩, True.intro⟩, step98252⟩, True.intro⟩, step98253⟩, True.intro⟩, step98254⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48015 : Forces 13 101 9 [3,0,1,0,5,0,7,0,0,8,4,2] [] Required := by
  refine priced 10000 [(833,p 0x194c941c78e628b14830e1882),(1667,p 0x154c841c78e628b14830e1882)] ?_
  decide +kernel

theorem step20939 : Forces 13 101 8 [3,0,1,0,5,0,7,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step48009 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step48010⟩, True.intro⟩, step48011⟩, True.intro⟩, step48012⟩, True.intro⟩, step48013⟩, step48014⟩, step48015⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48016 : Forces 13 101 9 [3,0,1,0,5,0,0,7,0,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f1483162882),(1,p 0x65925282688e628d1083122082),(1,p 0x194c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step48017 : Forces 13 101 9 [3,8,1,0,5,0,0,7,0,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x32c98941344831468c41852082902),(1,p 0x1525291e318c),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step48018 : Forces 13 101 9 [3,0,1,8,5,0,0,7,0,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a09a6418a1cc4162882),(1,p 0x196494a09a2398a18c4122082),(1,p 0xca64a5044f18c50e1882)] ?_
  decide +kernel

theorem step48019 : Forces 13 101 9 [3,0,1,0,5,8,0,7,0,0,4,2] [] Required := by
  refine priced 10000 [(833,p 0x32c98941324e610728d1883162882),(834,p 0x3299294111ce60e728910830e1882)] ?_
  decide +kernel

theorem step98255 : Forces 13 101 10 [3,0,1,0,5,0,8,7,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step251186 : Forces 13 101 12 [3,9,1,0,5,0,8,7,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step251187 : Forces 13 101 12 [3,9,1,11,5,0,8,7,0,0,4,2] [] Required := by
  refine collision 0 2 2 4 12 ?_
  decide +kernel

theorem step251188 : Forces 13 101 12 [3,9,1,0,5,11,8,7,0,0,4,2] [] Required := by
  refine priced 5 [(1,p 0x194c94a04a4e2c520c2104),(2,p 0x2a4a52)] ?_
  decide +kernel

theorem step251189 : Forces 13 101 12 [3,9,1,0,5,0,8,7,11,0,4,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e4c831468c41852082902),(1,p 0x318c)] ?_
  decide +kernel

theorem step251190 : Forces 13 101 12 [3,9,1,0,5,0,8,7,0,11,4,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step164243 : Forces 13 101 11 [3,9,1,0,5,0,8,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step251186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step251187⟩, True.intro⟩, step251188⟩, True.intro⟩, True.intro⟩, step251189⟩, step251190⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98256 : Forces 13 101 10 [3,9,1,0,5,0,8,7,0,0,4,2] [] Required := by
  refine advance 1 3 ?_ step164243
  decide +kernel

theorem step98257 : Forces 13 101 10 [3,0,1,9,5,0,8,7,0,0,4,2] [] Required := by
  refine collision 2 5 6 8 15 ?_
  decide +kernel

theorem step98258 : Forces 13 101 10 [3,0,1,0,5,9,8,7,0,0,4,2] [] Required := by
  refine priced 4 [(1,p 0x655252812938b14830e1882)] ?_
  decide +kernel

theorem step98259 : Forces 13 101 10 [3,0,1,0,5,0,8,7,9,0,4,2] [] Required := by
  refine priced 9998 [(556,p 0x19314918a40c51c992628f1c831a2882),(277,p 0x19314918a40c51c992628d1883162882)] ?_
  decide +kernel

theorem step98260 : Forces 13 101 10 [3,0,1,0,5,0,8,7,0,9,4,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step48020 : Forces 13 101 9 [3,0,1,0,5,0,8,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step98255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step98256⟩, True.intro⟩, step98257⟩, True.intro⟩, step98258⟩, True.intro⟩, True.intro⟩, step98259⟩, step98260⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48021 : Forces 13 101 9 [3,0,1,0,5,0,0,7,8,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x32629231482a992628d1883162882)] ?_
  decide +kernel

theorem step48022 : Forces 13 101 9 [3,0,1,0,5,0,0,7,0,8,4,2] [] Required := by
  refine priced 10000 [(833,p 0x1931282a890628d1883162882),(417,p 0x1525282288e628b14830e1882),(417,p 0x4a5244f18c50e1882)] ?_
  decide +kernel

theorem step20940 : Forces 13 101 8 [3,0,1,0,5,0,0,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step48016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step48017⟩, True.intro⟩, step48018⟩, True.intro⟩, step48019⟩, step48020⟩, True.intro⟩, step48021⟩, step48022⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48023 : Forces 13 101 9 [3,0,1,0,5,0,0,0,7,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f1483162882),(1,p 0x64c5249a688e628d1083122082),(1,p 0x314a2689e318a14840e1882)] ?_
  decide +kernel

theorem step48024 : Forces 13 101 9 [3,8,1,0,5,0,0,0,7,0,4,2] [] Required := by
  refine priced 10001 [(667,p 0x32629265344831468c41852082902),(666,p 0x1931492699e398a2c520c2104),(1334,p 0x89e318c),(666,p 0x1e318c)] ?_
  decide +kernel

theorem step48025 : Forces 13 101 9 [3,0,1,8,5,0,0,0,7,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x193149329a6418a1cc4162882),(1,p 0x193149269a2398a18c4122082),(1,p 0x18a51344f18c50e1882)] ?_
  decide +kernel

theorem step98261 : Forces 13 101 10 [3,0,1,0,5,8,0,0,7,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f1483162882),(1,p 0x3262924d320e60e728d1083122082),(1,p 0xc5289a239cc14840e1882)] ?_
  decide +kernel

theorem step98262 : Forces 13 101 10 [3,9,1,0,5,8,0,0,7,0,4,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step98263 : Forces 13 101 10 [3,0,1,9,5,8,0,0,7,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xc98a4994c939841ca1ce4162882),(1,p 0x64c5249a641cc1ce5122082),(1,p 0x62944d11ce60e1882)] ?_
  decide +kernel

theorem step98264 : Forces 13 101 10 [3,0,1,0,5,8,9,0,7,0,4,2] [] Required := by
  refine priced 10000 [(484,p 0x19314932520e250612828f1c831a3082),(645,p 0xc98a493250710830b14830e1882),(161,p 0x64b524990838b14830e1882),(484,p 0x529421080e1882)] ?_
  decide +kernel

theorem step98265 : Forces 13 101 10 [3,0,1,0,5,8,0,9,7,0,4,2] [] Required := by
  refine priced 10000 [(1000,p 0x19314918a41324e612728d1883162882),(111,p 0xc98a4911ce60e1882),(333,p 0x14a50f1ce60e1882)] ?_
  decide +kernel

theorem step98266 : Forces 13 101 10 [3,0,1,0,5,8,0,0,7,9,4,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step48026 : Forces 13 101 9 [3,0,1,0,5,8,0,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step98261 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step98262⟩, True.intro⟩, step98263⟩, True.intro⟩, True.intro⟩, step98264⟩, step98265⟩, True.intro⟩, step98266⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98267 : Forces 13 101 10 [3,0,1,0,5,0,8,0,7,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step251191 : Forces 13 101 12 [3,9,1,0,5,0,8,0,7,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step251192 : Forces 13 101 12 [3,9,1,11,5,0,8,0,7,0,4,2] [] Required := by
  refine collision 0 2 2 4 12 ?_
  decide +kernel

theorem step251193 : Forces 13 101 12 [3,9,1,0,5,11,8,0,7,0,4,2] [] Required := by
  refine priced 25 [(1,p 0xc98a495250712830841468c41852082902),(3,p 0x193149264a0e2c520c2104),(5,p 0x4210)] ?_
  decide +kernel

theorem step251194 : Forces 13 101 12 [3,9,1,0,5,0,8,11,7,0,4,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e4c831468c41852082902),(1,p 0x318c)] ?_
  decide +kernel

theorem step251195 : Forces 13 101 12 [3,9,1,0,5,0,8,0,7,11,4,2] [] Required := by
  refine priced 10002 [(556,p 0x2a4a0e3c731458a41852082902),(2222,p 0x26420e3c63142908),(555,p 0x42103463142908)] ?_
  decide +kernel

theorem step164244 : Forces 13 101 11 [3,9,1,0,5,0,8,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step251191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step251192⟩, True.intro⟩, step251193⟩, True.intro⟩, step251194⟩, True.intro⟩, step251195⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98268 : Forces 13 101 10 [3,9,1,0,5,0,8,0,7,0,4,2] [] Required := by
  refine advance 1 3 ?_ step164244
  decide +kernel

theorem step98269 : Forces 13 101 10 [3,0,1,9,5,0,8,0,7,0,4,2] [] Required := by
  refine priced 18 [(1,p 0xc98a499250726418a1cc4162882),(1,p 0xc98a493250722398a18c4122082),(1,p 0xc528990838f18c50e1882)] ?_
  decide +kernel

theorem step98270 : Forces 13 101 10 [3,0,1,0,5,9,8,0,7,0,4,2] [] Required := by
  refine priced 10005 [(455,p 0x19314932520e250612828f1c831a2882),(454,p 0xc98a493250710830b1483121882),(455,p 0xc98a493250710830b14830e1882)] ?_
  decide +kernel

theorem step98271 : Forces 13 101 10 [3,0,1,0,5,0,8,9,7,0,4,2] [] Required := by
  refine priced 9998 [(556,p 0x19314918a40c51c992628f1c831a2882),(277,p 0x19314918a40c51c992628d1883162882)] ?_
  decide +kernel

theorem step98272 : Forces 13 101 10 [3,0,1,0,5,0,8,0,7,9,4,2] [] Required := by
  refine priced 10000 [(48,p 0x64b41ca92629120831a3082),(104,p 0x64b41ca92628f1c831a3082),(48,p 0x64b41ca90628f1c831a3082),(19,p 0x64b41c890628f1c83162882),(200,p 0x64b41c890628d1883162882),(200,p 0x64a41c890628d1883162882),(19,p 0x5ca41c890628d1883162882),(19,p 0x5c841c88e628d1483162882),(57,p 0x5c841c88e628b1483122082),(38,p 0x54841c88e628b1483122082),(19,p 0x54841c88c628b1483122082),(915,p 0x44841c78c628910830e1882)] ?_
  decide +kernel

theorem step48027 : Forces 13 101 9 [3,0,1,0,5,0,8,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step98267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step98268⟩, True.intro⟩, step98269⟩, True.intro⟩, step98270⟩, True.intro⟩, step98271⟩, True.intro⟩, step98272⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48028 : Forces 13 101 9 [3,0,1,0,5,0,0,8,7,0,4,2] [] Required := by
  refine priced 10003 [(208,p 0x326292314832992628d1883162882),(417,p 0x32629231482a992628d1883162882),(417,p 0x3262922d4826990628d1883162082)] ?_
  decide +kernel

theorem step48029 : Forces 13 101 9 [3,0,1,0,5,0,0,0,7,8,4,2] [] Required := by
  refine priced 10000 [(48,p 0xcaea92629120831a3082),(104,p 0xcaea92628f1c831a3082),(48,p 0xcaea90628f1c831a3082),(19,p 0xcae890628f1c83162882),(200,p 0xcae890628d1883162882),(200,p 0xcaa890628d1883162882),(19,p 0xbaa890628d1883162882),(19,p 0xba288e628d1483162882),(57,p 0xba288e628b1483122082),(38,p 0xaa288e628b1483122082),(19,p 0xaa288c628b1483122082),(915,p 0x8a278c628910830e1882)] ?_
  decide +kernel

theorem step20941 : Forces 13 101 8 [3,0,1,0,5,0,0,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step48023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step48024⟩, True.intro⟩, step48025⟩, True.intro⟩, step48026⟩, step48027⟩, step48028⟩, True.intro⟩, step48029⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20942 : Forces 13 101 8 [3,0,1,0,5,0,0,0,0,7,4,2] [] Required := by
  refine priced 8 [(1,p 0x329a288e628b14830e1882),(1,p 0x2a9a278c628b14830e1882)] ?_
  decide +kernel

theorem step9437 : Forces 13 101 7 [3,0,1,0,5,0,0,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step20935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step20936⟩, True.intro⟩, step20937⟩, True.intro⟩, step20938⟩, step20939⟩, step20940⟩, step20941⟩, step20942⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3629 : Forces 13 101 6 [3,0,1,0,5,0,0,0,0,0,4,2] [] Required := by
  refine advance 10 12 ?_ step9437
  decide +kernel

end Pure13L101
