import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step1051 : Forces 13 101 5 [0,1,0,0,0,0,0,0,0,0,2,3] [4] Required := by
  refine priced 18 [(1,p 0x32cb29a689e58a310b),(1,p 0x32ca69a279a4883109),(1,p 0x329a689e6963863107),(6,p 0x3)] ?_
  decide +kernel

theorem step1052 : Forces 13 101 5 [4,1,0,0,0,0,0,0,0,0,2,3] [] Required := by
  refine collision 0 2 10 12 5 ?_
  decide +kernel

theorem step1053 : Forces 13 101 5 [0,1,4,0,0,0,0,0,0,0,2,3] [] Required := by
  refine collision 1 3 10 12 5 ?_
  decide +kernel

theorem step1054 : Forces 13 101 5 [0,1,0,4,0,0,0,0,0,0,2,3] [] Required := by
  refine priced 10002 [(471,p 0x196595d344829068a310b),(117,p 0x196574d13c729058a3109),(118,p 0x196534d13c72905883109),(118,p 0x196534d13c62904883109),(117,p 0x196534513c62904883109),(353,p 0x195d34513462904883109),(3530,p 0x3)] ?_
  decide +kernel

theorem step9121 : Forces 13 101 7 [0,1,0,0,4,0,0,0,0,0,2,3] [6] Required := by
  refine priced 18 [(1,p 0x196594d320c51e58a310b),(1,p 0x196534d11cc51a4883109),(1,p 0x194d344f18c5163863107),(6,p 0x3)] ?_
  decide +kernel

theorem step45813 : Forces 13 101 9 [6,1,0,0,4,0,0,0,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2ca6990628f2c518828c2),(1,p 0xcb29a688e628d24418820c2),(1,p 0xca69a278c628b1c318818c2)] ?_
  decide +kernel

theorem step45814 : Forces 13 101 9 [6,1,8,0,4,0,0,0,0,0,2,3] [] Required := by
  refine priced 10000 [(417,p 0x6596534c831478a41852082902),(416,p 0x6594d344731468a41852082102),(1250,p 0x6534d13c63142908)] ?_
  decide +kernel

theorem step45815 : Forces 13 101 9 [6,1,0,8,4,0,0,0,0,0,2,3] [] Required := by
  refine priced 9999 [(370,p 0x6596534c831439882c518828c2),(741,p 0x6595d344831439882c518828c2),(370,p 0xba689e318c)] ?_
  decide +kernel

theorem step45816 : Forces 13 101 9 [6,1,0,0,4,8,0,0,0,0,2,3] [] Required := by
  refine priced 9998 [(385,p 0x65965324e610728f34618828c2),(384,p 0x65965324e610728f2c518828c2),(769,p 0x6554d11ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step94012 : Forces 13 101 10 [6,1,0,0,4,0,8,0,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step94013 : Forces 13 101 10 [6,1,9,0,4,0,8,0,0,0,2,3] [] Required := by
  refine priced 10001 [(317,p 0x32cb24a0e4c831478a41852082902),(318,p 0x32ca64a0e44831468a41852082902),(159,p 0x32ca64a0e3c731458a41852082102),(1428,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step94014 : Forces 13 101 10 [6,1,0,9,4,0,8,0,0,0,2,3] [] Required := by
  refine priced 9999 [(370,p 0x32cb24a0e4c831439882c518828c2),(741,p 0x32cae4a0e44831439882c518828c2),(370,p 0x174c8420318c)] ?_
  decide +kernel

theorem step94015 : Forces 13 101 10 [6,1,0,0,4,9,8,0,0,0,2,3] [] Required := by
  refine priced 10000 [(833,p 0x32cae4a0e250610828f2c518828c2),(417,p 0xcae990838b1c318818c2),(417,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step94016 : Forces 13 101 10 [6,1,0,0,4,0,8,9,0,0,2,3] [] Required := by
  refine priced 9999 [(833,p 0x32c98940949c990628f2c518828c2),(834,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step94017 : Forces 13 101 10 [6,1,0,0,4,0,8,0,9,0,2,3] [] Required := by
  refine priced 9998 [(333,p 0x32629264b41c992628f34618828c2),(667,p 0x32629254941c890628d2c518820c2),(333,p 0x325a924c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step94018 : Forces 13 101 10 [6,1,0,0,4,0,8,0,0,9,2,3] [] Required := by
  refine priced 10002 [(75,p 0x1964a41c990628f34518828c2),(298,p 0x1964a41c990628f2c518828c2),(75,p 0x1964941c990628f2c518828c2),(74,p 0x1964941c890628f2c518828c2),(299,p 0x1964941c890628d2c518828c2),(75,p 0x1954841c890628d2c518818c2),(149,p 0x154c841c78e628d1c318818c2),(373,p 0x1544841c78e628b1c318818c2),(149,p 0x4c842078c628b1c318818c2)] ?_
  decide +kernel

theorem step45817 : Forces 13 101 9 [6,1,0,0,4,0,8,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step94012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94013⟩, step94014⟩, True.intro⟩, step94015⟩, True.intro⟩, step94016⟩, step94017⟩, step94018⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45818 : Forces 13 101 9 [6,1,0,0,4,0,0,8,0,0,2,3] [] Required := by
  refine priced 9999 [(833,p 0x659312826990628f2c518828c2),(834,p 0x65325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step45819 : Forces 13 101 9 [6,1,0,0,4,0,0,0,8,0,2,3] [] Required := by
  refine priced 10004 [(485,p 0x64c524cae992628f34618828c2),(153,p 0x64c524ba6890628d2c518828c2),(255,p 0x64c5249a688e628d2c518820c2),(383,p 0x64b5249a278e628b1c318818c2),(51,p 0x44f18c60e18c4)] ?_
  decide +kernel

theorem step45820 : Forces 13 101 9 [6,1,0,0,4,0,0,0,0,8,2,3] [] Required := by
  refine priced 9999 [(526,p 0x32ba6890628f2c518828c2),(1053,p 0x2e9a278c628b1c318818c2),(1053,p 0x1345134631458e18c4),(526,p 0x4d13c63182108)] ?_
  decide +kernel

theorem step20192 : Forces 13 101 8 [6,1,0,0,4,0,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step45813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45814⟩, step45815⟩, True.intro⟩, step45816⟩, step45817⟩, step45818⟩, step45819⟩, step45820⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9122 : Forces 13 101 7 [6,1,0,0,4,0,0,0,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step20192
  decide +kernel

theorem step9123 : Forces 13 101 7 [0,1,6,0,4,0,0,0,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0xcb2ca6990628f14830a410b),(1,p 0xcb29a688e628d1083084109),(1,p 0x194d344f18c50a4207),(6,p 0x3)] ?_
  decide +kernel

theorem step9124 : Forces 13 101 7 [0,1,0,6,4,0,0,0,0,0,2,3] [] Required := by
  refine priced 10000 [(294,p 0xcb2caa992628731068a310b),(294,p 0xcb2ba6890628731058a310b),(294,p 0xcb2ba6890628631058a310b),(589,p 0x6554d13c73143863107),(3823,p 0x3)] ?_
  decide +kernel

theorem step9125 : Forces 13 101 7 [0,1,0,0,4,6,0,0,0,0,2,3] [] Required := by
  refine priced 10003 [(61,p 0xcb2cb261cc30e51e78e310f),(106,p 0xcb2ca649cc24e51e78c310d),(580,p 0xcb2ca649cc20e51e58a310b),(228,p 0xcae9a239cc1ce51a3863107),(301,p 0x6534d11ce6163863107),(228,p 0x65344f1ce6163863107),(73,p 0x94a43863107),(3548,p 0x3)] ?_
  decide +kernel

theorem step9126 : Forces 13 101 7 [0,1,0,0,4,0,6,0,0,0,2,3] [] Required := by
  refine priced 40 [(1,p 0xcb2c98839324c51e58a310b),(2,p 0xcb2a92839120c51e58a310b),(1,p 0xcb2992839120c51658a3107),(1,p 0xcaa992838f1cc5163863107),(1,p 0xcaa890838f1cc5163863107),(1,p 0x5),(14,p 0x3)] ?_
  decide +kernel

theorem step9127 : Forces 13 101 7 [0,1,0,0,4,0,0,6,0,0,2,3] [] Required := by
  refine priced 10000 [(833,p 0xcb262504d320c51e58a310b),(834,p 0xca64a5044f18c5163863107),(3333,p 0x3)] ?_
  decide +kernel

theorem step9128 : Forces 13 101 7 [0,1,0,0,4,0,0,0,6,0,2,3] [] Required := by
  refine priced 10002 [(247,p 0xc98a49965324c51e68c310d),(123,p 0xc98a4994d324c51e68c310d),(247,p 0xc98a4994d324c51e68a310b),(618,p 0xc98a4934cf1cc5165863107),(4197,p 0x3)] ?_
  decide +kernel

theorem step9129 : Forces 13 101 7 [0,1,0,0,4,0,0,0,0,6,2,3] [] Required := by
  refine priced 10002 [(75,p 0x65955320c51e68a310b),(298,p 0x65955320c51e58a310b),(75,p 0x6594d320c51e58a310b),(74,p 0x6594d120c51e58a310b),(299,p 0x6594d120c51a58a310b),(75,p 0x65545120c51a58a3107),(149,p 0x55344f1cc51a3863107),(373,p 0x55144f1cc5163863107),(149,p 0x4d13cf18c5163863107),(75,p 0xe7385),(3358,p 0x3)] ?_
  decide +kernel

theorem step3438 : Forces 13 101 6 [0,1,0,0,4,0,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step9121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, step9122⟩, True.intro⟩, step9123⟩, step9124⟩, True.intro⟩, step9125⟩, step9126⟩, step9127⟩, step9128⟩, step9129⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1055 : Forces 13 101 5 [0,1,0,0,4,0,0,0,0,0,2,3] [] Required := by
  refine advance 10 12 ?_ step3438
  decide +kernel

theorem step9130 : Forces 13 101 7 [0,1,0,0,0,4,0,0,0,0,2,3] [6] Required := by
  refine priced 18 [(1,p 0x196594c939889e58a310b),(1,p 0x196534c839879a4883109),(1,p 0x194d34473986963863107),(6,p 0x3)] ?_
  decide +kernel

theorem step45821 : Forces 13 101 9 [6,1,0,0,0,4,0,0,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2ca649cc44f2c518828c2),(1,p 0xcb29a641cc3cd24418820c2),(1,p 0xca69a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step45822 : Forces 13 101 9 [6,1,8,0,0,4,0,0,0,0,2,3] [] Required := by
  refine priced 10001 [(714,p 0x65955320e61e68a41852082102),(715,p 0x6574d120e61e58841842082102),(714,p 0x5d34cf1ce61a2108),(714,p 0x1344739c294a)] ?_
  decide +kernel

theorem step45823 : Forces 13 101 9 [6,1,0,8,0,4,0,0,0,0,2,3] [] Required := by
  refine priced 80 [(3,p 0x65965324e622394834618820c2),(1,p 0x65965324e622394824418820c2),(4,p 0x6594d320e61e314824418820c2),(4,p 0x6574d120e61e314824418818c2)] ?_
  decide +kernel

theorem step45824 : Forces 13 101 9 [6,1,0,0,8,4,0,0,0,0,2,3] [] Required := by
  refine priced 10001 [(265,p 0x65965324e612728f34618828c2),(105,p 0x65965324e610728f34618828c2),(265,p 0x65965324e610728f34518820c2),(423,p 0x6594d120e60e728d24418818c2),(318,p 0x6554d120e60e728b1c318818c2),(158,p 0x329a678e73091c318818c2)] ?_
  decide +kernel

theorem step45825 : Forces 13 101 9 [6,1,0,0,0,4,8,0,0,0,2,3] [] Required := by
  refine priced 10000 [(230,p 0x65964c41c620c4d13c718838c2),(919,p 0x6594c941c420c3cd24418820c2),(115,p 0x6534c941c420c3cb1c318818c2),(115,p 0x65344841c420c3cb1c318818c2),(115,p 0x65344841c420c3c91c318818c2)] ?_
  decide +kernel

theorem step94019 : Forces 13 101 10 [6,1,0,0,0,4,0,8,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step94020 : Forces 13 101 10 [6,1,9,0,0,4,0,8,0,0,2,3] [] Required := by
  refine priced 100 [(8,p 0x32c98941324e62268c41862082102),(1,p 0x195494a0890730d24420c2104),(4,p 0x194c94a0890730d24420c2104),(2,p 0x32992941120e61a2108),(1,p 0x2e992941120e61a2108),(1,p 0x2e992940f1ce61a2108),(1,p 0xb92948f1ce61a2108)] ?_
  decide +kernel

theorem step94021 : Forces 13 101 10 [6,1,0,9,0,4,0,8,0,0,2,3] [] Required := by
  refine priced 10001 [(167,p 0x32c98941324e622394834618828c2),(333,p 0x32c98941324e62239482c518820c2),(500,p 0x32c92941320e61e314824418820c2),(500,p 0x32b92941120e61e314824418818c2)] ?_
  decide +kernel

theorem step94022 : Forces 13 101 10 [6,1,0,0,9,4,0,8,0,0,2,3] [] Required := by
  refine priced 10000 [(417,p 0x32c98941324e610728f34618820c2),(416,p 0x32c98941324e610728f2c518820c2),(834,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step94023 : Forces 13 101 10 [6,1,0,0,0,4,9,8,0,0,2,3] [] Required := by
  refine priced 9999 [(196,p 0x32c98940c49c5a4c4d134618830c2),(196,p 0x32c96940949c4a4c44f24418820c2),(784,p 0x195c94a04a4e3cd24418820c2),(589,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step94024 : Forces 13 101 10 [6,1,0,0,0,4,0,8,9,0,2,3] [] Required := by
  refine priced 16 [(1,p 0x32629231482649cc44d34618820c2),(1,p 0x32629229482649cc44d24418820c2)] ?_
  decide +kernel

theorem step94025 : Forces 13 101 10 [6,1,0,0,0,4,0,8,0,9,2,3] [] Required := by
  refine priced 10001 [(370,p 0x192d282641cc44d24418820c2),(371,p 0x192d282241cc3cd24418820c2),(1111,p 0x1725282241cc3cd24418818c2)] ?_
  decide +kernel

theorem step45826 : Forces 13 101 9 [6,1,0,0,0,4,0,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step94019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94020⟩, step94021⟩, step94022⟩, True.intro⟩, step94023⟩, True.intro⟩, step94024⟩, step94025⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45827 : Forces 13 101 9 [6,1,0,0,0,4,0,0,8,0,2,3] [] Required := by
  refine priced 10000 [(211,p 0x64c524ca649cc4cf34618820c2),(263,p 0x64c524ca649cc44d34618820c2),(52,p 0x64c524ca649cc44d2c518820c2),(316,p 0x64c5249a641cc3cd24418820c2),(526,p 0x64c5249a641cc3cd24418818c2),(106,p 0xb5289a239cc3491c318818c2)] ?_
  decide +kernel

theorem step45828 : Forces 13 101 9 [6,1,0,0,0,4,0,0,0,8,2,3] [] Required := by
  refine priced 10001 [(714,p 0x32ba241cc3cd24418820c2),(715,p 0x329a241cc3cd24418818c2),(714,p 0x269a239cc34b1c318818c2),(714,p 0x111ce7162108)] ?_
  decide +kernel

theorem step20193 : Forces 13 101 8 [6,1,0,0,0,4,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step45821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45822⟩, step45823⟩, step45824⟩, True.intro⟩, step45825⟩, step45826⟩, step45827⟩, step45828⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9131 : Forces 13 101 7 [6,1,0,0,0,4,0,0,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step20193
  decide +kernel

theorem step9132 : Forces 13 101 7 [0,1,6,0,0,4,0,0,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0xcb2ca649cc44f14830a410b),(1,p 0xcb29a641cc3cd1083084109),(1,p 0x194d344739868a4207),(6,p 0x3)] ?_
  decide +kernel

theorem step9133 : Forces 13 101 7 [0,1,0,6,0,4,0,0,0,0,2,3] [] Required := by
  refine priced 10002 [(471,p 0xcb2cae49cc44829068a310b),(117,p 0xcb2ba641cc3c729058a3109),(118,p 0xcb29a641cc3c72905883109),(118,p 0xcb29a641cc3c62904883109),(117,p 0xcb29a241cc3c62904883109),(353,p 0xcae9a241cc3462904883109),(3530,p 0x3)] ?_
  decide +kernel

theorem step9134 : Forces 13 101 7 [0,1,0,0,6,4,0,0,0,0,2,3] [] Required := by
  refine priced 10003 [(61,p 0xcb2cb261cc30e51e78e310f),(106,p 0xcb2ca649cc24e51e78c310d),(580,p 0xcb2ca649cc20e51e58a310b),(228,p 0xcae9a239cc1ce51a3863107),(301,p 0x6534d11ce6163863107),(228,p 0x65344f1ce6163863107),(73,p 0x94a43863107),(3548,p 0x3)] ?_
  decide +kernel

theorem step9135 : Forces 13 101 7 [0,1,0,0,0,4,6,0,0,0,2,3] [] Required := by
  refine priced 10000 [(86,p 0xcb2c98838c418ca68903111),(29,p 0xcb2c98838c4189a68903111),(86,p 0xcb2c98838c41899e78e310f),(891,p 0xcb2992838841879a4883109),(431,p 0x6534c841c6963863107),(3621,p 0x3)] ?_
  decide +kernel

theorem step9136 : Forces 13 101 7 [0,1,0,0,0,4,0,6,0,0,2,3] [] Required := by
  refine priced 4999 [(20,p 0xcb2625064c3989a278e310d),(273,p 0xcb262504c939889e68c3109),(192,p 0xcb25a504c839889a4883109),(20,p 0xcae4a5044839879a4883107),(111,p 0xca64a504483986924883107),(91,p 0x324a524473986923863105)] ?_
  decide +kernel

theorem step9137 : Forces 13 101 7 [0,1,0,0,0,4,0,0,6,0,2,3] [] Required := by
  refine priced 10002 [(441,p 0xc98a4994c939899e68c3109),(147,p 0xc98a4994c939879a4883109),(687,p 0xc98a4934c839879a4883109),(49,p 0xc98a4933c739879a3863107),(147,p 0x1529492678e73062943863107),(3823,p 0x3)] ?_
  decide +kernel

theorem step9138 : Forces 13 101 7 [0,1,0,0,0,4,0,0,0,6,2,3] [] Required := by
  refine priced 9998 [(45,p 0x6595cb3989a278c310d),(128,p 0x6595cb3988a268c310d),(45,p 0x65954a39889e68c310d),(21,p 0x65944839889e6883109),(12,p 0x65944839889a4883109),(145,p 0x65944839879a4883109),(160,p 0x65544839879a4883109),(602,p 0x5d544839879a4883109),(21,p 0x5d544839879a4863107),(157,p 0x5d544839879a3863107),(20,p 0x5d344839879a3863107),(140,p 0x5d144839879a3863107),(66,p 0x4d14483986923863107),(140,p 0x4d13c73986923863107),(3298,p 0x3)] ?_
  decide +kernel

theorem step3439 : Forces 13 101 6 [0,1,0,0,0,4,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step9130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, step9131⟩, True.intro⟩, step9132⟩, step9133⟩, step9134⟩, True.intro⟩, step9135⟩, step9136⟩, step9137⟩, step9138⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1056 : Forces 13 101 5 [0,1,0,0,0,4,0,0,0,0,2,3] [] Required := by
  refine advance 10 12 ?_ step3439
  decide +kernel

theorem step9139 : Forces 13 101 7 [0,1,0,0,0,0,4,0,0,0,2,3] [6] Required := by
  refine priced 18 [(1,p 0x1965925072689e58a310b),(1,p 0x1965325072279a4883109),(1,p 0x194d321071e6963863107),(6,p 0x3)] ?_
  decide +kernel

theorem step45829 : Forces 13 101 9 [6,1,0,0,0,0,4,0,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0xcb2c92839344f2c518828c2),(1,p 0xcb299283913cd24418820c2),(1,p 0xca6990838f34b1c318818c2)] ?_
  decide +kernel

theorem step45830 : Forces 13 101 9 [6,1,8,0,0,0,4,0,0,0,2,3] [] Required := by
  refine priced 9999 [(1333,p 0x6594c941c89e58a41852082102),(667,p 0x65344841c7962108),(1000,p 0x4d121071e294a)] ?_
  decide +kernel

theorem step94026 : Forces 13 101 10 [6,1,0,8,0,0,4,0,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x65964941c9a239482c518828c2),(1,p 0x6594c941c89e314824418820c2),(1,p 0x6534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step94027 : Forces 13 101 10 [6,1,9,8,0,0,4,0,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4d11ca40a51852882942),(1,p 0x6594c941c89e3148),(1,p 0x6534c841c79a2948)] ?_
  decide +kernel

theorem step94028 : Forces 13 101 10 [6,1,0,8,9,0,4,0,0,0,2,3] [] Required := by
  refine priced 10004 [(142,p 0x32cb2620e4c8314418834618828c2),(213,p 0x32cb25a0e44831439882c518828c2),(638,p 0x32caa4a0e44831439882c518820c2),(213,p 0x32ca64a0e447314318824418820c2),(71,p 0xca6890838f18c50e18c4)] ?_
  decide +kernel

theorem step94029 : Forces 13 101 10 [6,1,0,8,0,9,4,0,0,0,2,3] [] Required := by
  refine priced 10002 [(833,p 0x32ca64a0e210622394824418820c2),(834,p 0x32ca64a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step94030 : Forces 13 101 10 [6,1,0,8,0,0,4,9,0,0,2,3] [] Required := by
  refine priced 10002 [(577,p 0x32c98940c49c9a2414834618828c2),(385,p 0x32b92940949c89e294824418820c2),(192,p 0x194c94a089a294824418818c2),(192,p 0x324a523cb14a40e18c4)] ?_
  decide +kernel

theorem step94031 : Forces 13 101 10 [6,1,0,8,0,0,4,0,9,0,2,3] [] Required := by
  refine priced 10004 [(242,p 0x32629264c41c9a239482c518828c2),(434,p 0x32629254941c9a239482c518820c2),(145,p 0x3262924c941c89e31482c518820c2),(387,p 0x3262924c941c89e314824418820c2),(145,p 0x3262924c941c89e294824418820c2)] ?_
  decide +kernel

theorem step94032 : Forces 13 101 10 [6,1,0,8,0,0,4,0,0,9,2,3] [] Required := by
  refine priced 10000 [(231,p 0x1964c41c9a241482c518828c2),(47,p 0x1954941c89e31482c518828c2),(926,p 0x194c941c89e314824418820c2),(46,p 0x194c941c79e294824418820c2),(833,p 0x9a2420e3cb14a40e18c4)] ?_
  decide +kernel

theorem step45831 : Forces 13 101 9 [6,1,0,8,0,0,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step94026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94027⟩, True.intro⟩, step94028⟩, step94029⟩, True.intro⟩, step94030⟩, step94031⟩, step94032⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94033 : Forces 13 101 10 [6,1,0,0,8,0,4,0,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step94034 : Forces 13 101 10 [6,1,9,0,8,0,4,0,0,0,2,3] [] Required := by
  refine priced 20 [(2,p 0x32ca64a0e44831458a41852082102),(1,p 0x1965325071e398a2c420c2104),(2,p 0xaa689083873182108)] ?_
  decide +kernel

theorem step94035 : Forces 13 101 10 [6,1,0,9,8,0,4,0,0,0,2,3] [] Required := by
  refine priced 10004 [(142,p 0x32cb2620e4c8314418834618828c2),(213,p 0x32cb25a0e44831439882c518828c2),(638,p 0x32caa4a0e44831439882c518820c2),(213,p 0x32ca64a0e447314318824418820c2),(71,p 0xca6890838f18c50e18c4)] ?_
  decide +kernel

theorem step94036 : Forces 13 101 10 [6,1,0,0,8,9,4,0,0,0,2,3] [] Required := by
  refine priced 25 [(1,p 0x32caa4a0e250610828f2c518820c2),(1,p 0x32ca64a0e210610828f24418820c2),(1,p 0x19653250710830d24418818c2),(2,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step158121 : Forces 13 101 11 [6,1,0,0,8,0,4,9,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step158122 : Forces 13 101 11 [6,1,10,0,8,0,4,9,0,0,2,3] [] Required := by
  refine priced 11 [(1,p 0x196494a04a4e44831458a41852082102),(1,p 0xcae4a50252722398a2c420c2104)] ?_
  decide +kernel

theorem step158123 : Forces 13 101 11 [6,1,0,10,8,0,4,9,0,0,2,3] [] Required := by
  refine priced 8 [(1,p 0x1964b4a04a4e44831439882c518820c2)] ?_
  decide +kernel

theorem step158124 : Forces 13 101 11 [6,1,0,0,8,10,4,9,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step158125 : Forces 13 101 11 [6,1,0,0,8,0,4,9,10,0,2,3] [] Required := by
  refine priced 10001 [(130,p 0x19314918a40b51c992629134618828c2),(779,p 0x19314918a40b51c992628f2c518828c2),(520,p 0xc63091c318818c2)] ?_
  decide +kernel

theorem step158126 : Forces 13 101 11 [6,1,0,0,8,0,4,9,0,10,2,3] [] Required := by
  refine priced 5002 [(278,p 0xc98940b49c990628f2c518828c2),(833,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step94037 : Forces 13 101 10 [6,1,0,0,8,0,4,9,0,0,2,3] [] Required := by
  refine splitGap ?_ step158121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158122⟩, step158123⟩, True.intro⟩, step158124⟩, True.intro⟩, True.intro⟩, step158125⟩, step158126⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step94038 : Forces 13 101 10 [6,1,0,0,8,0,4,0,9,0,2,3] [] Required := by
  refine priced 10002 [(714,p 0x3262925c941c990628f2c518828c2),(715,p 0x3262924c941c88e628b24418818c2)] ?_
  decide +kernel

theorem step94039 : Forces 13 101 10 [6,1,0,0,8,0,4,0,0,9,2,3] [] Required := by
  refine priced 9999 [(294,p 0x1964b41c990628f2c518828c2),(588,p 0x1954a41c890628f2c518820c2),(883,p 0x1544841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step45832 : Forces 13 101 9 [6,1,0,0,8,0,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step94033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step94034⟩, step94035⟩, True.intro⟩, step94036⟩, True.intro⟩, step94037⟩, step94038⟩, step94039⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step45833 : Forces 13 101 9 [6,1,0,0,0,8,4,0,0,0,2,3] [] Required := by
  refine priced 10000 [(230,p 0x65964c41c620c4d13c718838c2),(919,p 0x6594c941c420c3cd24418820c2),(115,p 0x6534c941c420c3cb1c318818c2),(115,p 0x65344841c420c3cb1c318818c2),(115,p 0x65344841c420c3c91c318818c2)] ?_
  decide +kernel

theorem step45834 : Forces 13 101 9 [6,1,0,0,0,0,4,8,0,0,2,3] [] Required := by
  refine priced 10001 [(714,p 0x659312816939344f2c518828c2),(715,p 0x3299294113cb24418818c2)] ?_
  decide +kernel

theorem step45835 : Forces 13 101 9 [6,1,0,0,0,0,4,0,8,0,2,3] [] Required := by
  refine priced 10004 [(179,p 0x64c524c96839344f2c518828c2),(535,p 0x64c524a92839344f2c518828c2),(715,p 0x64c52499283913cb24418818c2)] ?_
  decide +kernel

theorem step45836 : Forces 13 101 9 [6,1,0,0,0,0,4,0,0,8,2,3] [] Required := by
  refine priced 10002 [(123,p 0x32c98839344f2c518828c2),(124,p 0x32c98839144f2c518820c2),(988,p 0x3299283913cd24418820c2),(987,p 0x1344841c79648e18c4),(741,p 0x162108)] ?_
  decide +kernel

theorem step20194 : Forces 13 101 8 [6,1,0,0,0,0,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step45829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step45830⟩, step45831⟩, step45832⟩, step45833⟩, True.intro⟩, step45834⟩, step45835⟩, step45836⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9140 : Forces 13 101 7 [6,1,0,0,0,0,4,0,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step20194
  decide +kernel

theorem step9141 : Forces 13 101 7 [0,1,6,0,0,0,4,0,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0xcb2c92839344f14830a410b),(1,p 0xcb299283913cd1083084109),(1,p 0x194d321071e68a4207),(6,p 0x3)] ?_
  decide +kernel

theorem step9142 : Forces 13 101 7 [0,1,0,6,0,0,4,0,0,0,2,3] [] Required := by
  refine priced 10002 [(471,p 0xcb2c96839344829068a310b),(117,p 0xcb2b9283913c729058a3109),(118,p 0xcb299283913c72905883109),(118,p 0xcb299283913c62904883109),(117,p 0xcb299083913c62904883109),(353,p 0xcae99083913462904883109),(3530,p 0x3)] ?_
  decide +kernel

theorem step9143 : Forces 13 101 7 [0,1,0,0,6,0,4,0,0,0,2,3] [] Required := by
  refine priced 40 [(1,p 0xcb2c98839324c51e58a310b),(2,p 0xcb2a92839120c51e58a310b),(1,p 0xcb2992839120c51658a3107),(1,p 0xcaa992838f1cc5163863107),(1,p 0xcaa890838f1cc5163863107),(1,p 0x5),(14,p 0x3)] ?_
  decide +kernel

theorem step9144 : Forces 13 101 7 [0,1,0,0,0,6,4,0,0,0,2,3] [] Required := by
  refine priced 10000 [(86,p 0xcb2c98838c418ca68903111),(29,p 0xcb2c98838c4189a68903111),(86,p 0xcb2c98838c41899e78e310f),(891,p 0xcb2992838841879a4883109),(431,p 0x6534c841c6963863107),(3621,p 0x3)] ?_
  decide +kernel

theorem step9145 : Forces 13 101 7 [0,1,0,0,0,0,4,6,0,0,2,3] [] Required := by
  refine priced 10002 [(256,p 0xcb262503127269a268c310b),(257,p 0xcb2625031272689e58a310b),(513,p 0xca64a502527226964883107),(769,p 0x65325281e6963863107)] ?_
  decide +kernel

theorem step9146 : Forces 13 101 7 [0,1,0,0,0,0,4,0,6,0,2,3] [] Required := by
  refine priced 10001 [(435,p 0xc98a49929072699e68c310b),(217,p 0xc98a49525072679a58a3109),(218,p 0xc98a49525072679a4883109),(434,p 0xc98a49325071e7964883107),(1305,p 0x5),(2174,p 0x3)] ?_
  decide +kernel

theorem step9147 : Forces 13 101 7 [0,1,0,0,0,0,4,0,0,6,2,3] [] Required := by
  refine priced 10000 [(588,p 0x65929072289e58a3109),(588,p 0x5d521072279a4883109),(589,p 0x55121071e6963863107),(3529,p 0x3)] ?_
  decide +kernel

theorem step3440 : Forces 13 101 6 [0,1,0,0,0,0,4,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step9139 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, step9140⟩, True.intro⟩, step9141⟩, step9142⟩, step9143⟩, step9144⟩, True.intro⟩, step9145⟩, step9146⟩, step9147⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1057 : Forces 13 101 5 [0,1,0,0,0,0,4,0,0,0,2,3] [] Required := by
  refine advance 10 12 ?_ step3440
  decide +kernel

theorem step1058 : Forces 13 101 5 [0,1,0,0,0,0,0,4,0,0,2,3] [] Required := by
  refine priced 10000 [(175,p 0x1964c4a09a689e58a310b),(527,p 0x1964c4a09a689e58a3109),(175,p 0x1964c4a09a289a58a3109),(351,p 0x194c94a08a26964883107),(351,p 0x194c94a089e6963863107),(4210,p 0x3)] ?_
  decide +kernel

theorem step1059 : Forces 13 101 5 [0,1,0,0,0,0,0,0,4,0,2,3] [] Required := by
  refine priced 10001 [(435,p 0x19314932aa699e68c310b),(217,p 0x1931492a9a679a58a3109),(218,p 0x1931492a9a679a4883109),(434,p 0x1931492699e7964883107),(1305,p 0x5),(2174,p 0x3)] ?_
  decide +kernel

theorem step1060 : Forces 13 101 5 [0,1,0,0,0,0,0,0,0,4,2,3] [] Required := by
  refine priced 10000 [(588,p 0xcb2aa289e58a3109),(588,p 0xbaa8a279a4883109),(589,p 0xaa289e6963863107),(3529,p 0x3)] ?_
  decide +kernel

theorem step246 : Forces 13 101 4 [0,1,0,0,0,0,0,0,0,0,2,3] [] Required := by
  refine splitGap ?_ step1051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, step1052⟩, True.intro⟩, step1053⟩, step1054⟩, step1055⟩, step1056⟩, step1057⟩, step1058⟩, step1059⟩, step1060⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step247 : Forces 13 101 4 [0,1,0,0,0,0,0,0,0,0,0,2] [3] Required := by
  refine priced 18 [(1,p 0xcb2cb29a689e58a310b),(1,p 0xcb2ca69a279a4883109),(1,p 0xcb29a689e6963863107),(6,p 0x3)] ?_
  decide +kernel

theorem step3441 : Forces 13 101 6 [3,1,0,0,0,0,0,0,0,0,0,2] [5] Required := by
  refine priced 18 [(1,p 0x6596594d344f2c518828c2),(1,p 0x6596534d13cd24418820c2),(1,p 0x6594d344f34b1c318818c2)] ?_
  decide +kernel

theorem step3442 : Forces 13 101 6 [3,1,5,0,0,0,0,0,0,0,0,2] [] Required := by
  refine priced 9999 [(139,p 0x32cb2caa9a278c41862083102),(139,p 0x32cb2aaa9a278c41862082902),(416,p 0x32cb2aaa8a268a41852082902),(278,p 0x32caa9a279a48841842082102),(1667,p 0x32aa689e6962108),(555,p 0xcaa9a279a294a),(834,p 0xaa689e318c)] ?_
  decide +kernel

theorem step9148 : Forces 13 101 7 [3,1,0,5,0,0,0,0,0,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x32cb2ca69a239482c518828c2),(1,p 0x32cb29a689e314824418820c2),(1,p 0x32ca69a279a29481c318818c2)] ?_
  decide +kernel

theorem step9149 : Forces 13 101 7 [3,1,6,5,0,0,0,0,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x196596534d11ca40a51852882942),(1,p 0x32cb29a689e3148),(1,p 0x32ca69a279a2948)] ?_
  decide +kernel

theorem step9150 : Forces 13 101 7 [3,1,0,5,6,0,0,0,0,0,0,2] [] Required := by
  refine priced 9999 [(179,p 0x196596554c8314418834618828c2),(357,p 0x1965965344831439882c518828c2),(178,p 0x1965955344831439882c518828c2),(357,p 0x1965955344731439882c518828c2),(1072,p 0x32aa689e318c),(178,p 0x19294a2239ce)] ?_
  decide +kernel

theorem step20195 : Forces 13 101 8 [3,1,0,5,0,6,0,0,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1965965324e62239482c518828c2),(1,p 0x196594d320e61e314824418820c2),(1,p 0x196534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step20196 : Forces 13 101 8 [3,1,7,5,0,6,0,0,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0xcb2cb299273111ca40a51852882942),(1,p 0x196594d320e61e3148),(1,p 0x196534d11ce61a2948)] ?_
  decide +kernel

theorem step20197 : Forces 13 101 8 [3,1,0,5,7,6,0,0,0,0,0,2] [] Required := by
  refine priced 9998 [(41,p 0xcb2cb2a94730939441c834618830c2),(203,p 0xcb2cb2a92730839441c834618830c2),(203,p 0xcb2cb2a92730839439c834618830c2),(203,p 0xcb2caa990730839439c834618830c2),(244,p 0xcb2caa990730739439c82c518828c2),(1870,p 0xcaa9a239ce)] ?_
  decide +kernel

end Pure13L101
