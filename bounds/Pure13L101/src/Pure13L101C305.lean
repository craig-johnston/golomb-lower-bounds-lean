import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5106 : Forces 13 101 7 [1,3,0,0,0,2,0,0,0,0,5,0] [6] Required := by
  refine priced 18 [(1,p 0x64c62ccb2ca649cc44f2c518828c2),(1,p 0x64c62ccb29a641cc3cd24418820c2),(1,p 0x64c62cca69a239cc34b1c318818c2),(6,p 0x6318)] ?_
  decide +kernel

theorem step5107 : Forces 13 101 7 [1,3,6,0,0,2,0,0,0,0,5,0] [] Required := by
  refine priced 10002 [(10,p 0x32631665965528e62678e41862083102),(147,p 0x3263166595d324e62678e41862083102),(10,p 0x3263166595d324e62268c41862083102),(629,p 0x3263166595d324e62268c41842082102),(216,p 0x32631665955320e61e68841842082102),(216,p 0x3263166554d120e61a48841842082102),(245,p 0xc98c5994d13c73986922106),(246,p 0xc98c5974d13c7398314a),(3281,p 0x6318)] ?_
  decide +kernel

theorem step5108 : Forces 13 101 7 [1,3,0,6,0,2,0,0,0,0,5,0] [] Required := by
  refine priced 10003 [(208,p 0x3263166596572ce622414834618830c2),(209,p 0x32631665965324e622414834618830c2),(833,p 0x3263166594d320e61e314824418820c2),(139,p 0xc98c58c5284210),(278,p 0x64c62c4210),(3333,p 0x6318)] ?_
  decide +kernel

theorem step5109 : Forces 13 101 7 [1,3,0,0,6,2,0,0,0,0,5,0] [] Required := by
  refine priced 10002 [(211,p 0x3263166596572ce614728f34618830c2),(380,p 0x3263166595d324e610728f34618830c2),(506,p 0x3263166574d120e60e728d24318818c2),(295,p 0x3263166574cf1ce60e72891c318818c2)] ?_
  decide +kernel

theorem step5110 : Forces 13 101 7 [1,3,0,0,0,2,6,0,0,0,5,0] [] Required := by
  refine priced 10002 [(77,p 0x32631665964c41c620c5d344818840c2),(77,p 0x32631665964b41c5a0c5513c718838c2),(154,p 0x3263166594c941c4a0c44d24418820c2),(769,p 0x3263166594c941c420c3cd24418820c2),(154,p 0x3263166574c941c420c3cd24418818c2),(384,p 0x19318b329a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step5111 : Forces 13 101 7 [1,3,0,0,0,2,0,6,0,0,5,0] [] Required := by
  refine priced 10005 [(433,p 0x32631665931282a51cc45134618830c2),(22,p 0x32631665931282649cc44d34618830c2),(324,p 0x3263166592d282649cc44d24418820c2),(217,p 0x32631665729282241cc34d24418820c2),(151,p 0x32631665325282241cc3491c318818c2),(130,p 0xc98c59925291e39cc3491c318818c2),(152,p 0xc98c59725291e39cc3491c318818c2)] ?_
  decide +kernel

theorem step5112 : Forces 13 101 7 [1,3,0,0,0,2,0,0,6,0,5,0] [] Required := by
  refine priced 10003 [(128,p 0x32631664c524cae59cc54f34618830c2),(241,p 0x32631664c524ca649cc4cf34618830c2),(156,p 0x32631664c524ca649cc44d24418820c2),(652,p 0x32631664c5249a641cc3cd24418820c2),(29,p 0x32631664c5249a241cc3cd24418820c2),(184,p 0x3263165ca52499e39cc3491c318818c2)] ?_
  decide +kernel

theorem step5113 : Forces 13 101 7 [1,3,0,0,0,2,0,0,0,6,5,0] [] Required := by
  refine priced 9997 [(45,p 0x326316318a32cae59cc4d13c618830c2),(128,p 0x326316318a32cae59cc45134618830c2),(45,p 0x326316318a32caa51cc44f34618830c2),(21,p 0x326316318a32ca241cc44f34418820c2),(12,p 0x326316318a32ca241cc44d24418820c2),(145,p 0x326316318a32ca241cc3cd24418820c2),(160,p 0x326316318a32aa241cc3cd24418820c2),(602,p 0x326316318a2eaa241cc3cd24418820c2),(21,p 0x326316318a2eaa241cc3cd24318818c2),(157,p 0x326316318a2eaa241cc3cd1c318818c2),(20,p 0x326316318a2e9a241cc3cd1c318818c2),(140,p 0x326316318a2e8a241cc3cd1c318818c2),(66,p 0x326316318a268a241cc3491c318818c2),(140,p 0x326316318a2689e39cc3491c318818c2),(3298,p 0x6318)] ?_
  decide +kernel

theorem step11925 : Forces 13 101 8 [1,3,0,0,0,2,0,0,0,0,5,6] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca649cc44f2c518828c2),(1,p 0xcb29a641cc3cd24418820c2),(1,p 0xca69a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step11926 : Forces 13 101 8 [1,3,7,0,0,2,0,0,0,0,5,6] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step11927 : Forces 13 101 8 [1,3,0,7,0,2,0,0,0,0,5,6] [] Required := by
  refine priced 9997 [(333,p 0x65965528e622414834618830c2),(167,p 0x6595d324e622394824418820c2),(333,p 0x65955320e61e314824418820c2),(167,p 0x65755120e61e314824418820c2),(333,p 0x6574d120e61e314824418820c2)] ?_
  decide +kernel

theorem step11928 : Forces 13 101 8 [1,3,0,0,7,2,0,0,0,0,5,6] [] Required := by
  refine priced 10003 [(667,p 0x65965524e612728f34618830c2),(666,p 0x6554d11ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step11929 : Forces 13 101 8 [1,3,0,0,0,2,7,0,0,0,5,6] [] Required := by
  refine priced 10000 [(238,p 0x65964c41c620c4d13c718838c2),(794,p 0x6594c941c420c3cd24418820c2),(79,p 0x6574c841c420c3cd24318818c2),(159,p 0x6554c841c420c3cd24318818c2),(79,p 0x6554c841c420c3c91c318818c2),(159,p 0x5d344841c420c3491c318818c2)] ?_
  decide +kernel

theorem step26235 : Forces 13 101 9 [1,3,0,0,0,2,0,7,0,0,5,6] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step26236 : Forces 13 101 9 [1,3,8,0,0,2,0,7,0,0,5,6] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step26237 : Forces 13 101 9 [1,3,0,8,0,2,0,7,0,0,5,6] [] Required := by
  refine priced 9999 [(333,p 0x32c98941528e622414834618830c2),(334,p 0x32c96941324e622394824418820c2),(333,p 0x32b94941120e61e314824418820c2),(333,p 0x32b92941120e61a314824418820c2)] ?_
  decide +kernel

theorem step26238 : Forces 13 101 9 [1,3,0,0,8,2,0,7,0,0,5,6] [] Required := by
  refine priced 10004 [(667,p 0x32c98941528e612729134618830c2),(333,p 0x195494a078e73091c318818c2),(333,p 0x5c94a478e73091c318818c2)] ?_
  decide +kernel

theorem step26239 : Forces 13 101 9 [1,3,0,0,0,2,8,7,0,0,5,6] [] Required := by
  refine priced 9 [(1,p 0x32b94940949c4a4c44f24418820c2),(1,p 0xba64a503491c318818c2)] ?_
  decide +kernel

theorem step26240 : Forces 13 101 9 [1,3,0,0,0,2,0,7,8,0,5,6] [] Required := by
  refine priced 10000 [(370,p 0x32629231482a51cc4cf34618830c2),(124,p 0x32629231482649cc44d34618830c2),(247,p 0x32629231482649cc44d24418820c2),(123,p 0x32629231482649cc3cd24418820c2),(247,p 0x325a9229482649cc3cd24418820c2)] ?_
  decide +kernel

theorem step57541 : Forces 13 101 10 [1,3,0,0,0,2,0,7,0,8,5,6] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step57542 : Forces 13 101 10 [1,3,9,0,0,2,0,7,0,8,5,6] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step57543 : Forces 13 101 10 [1,3,0,9,0,2,0,7,0,8,5,6] [] Required := by
  refine priced 9997 [(333,p 0xc98941728e622414834618830c2),(167,p 0xc96941324e622394824418820c2),(833,p 0xb94941120e61e314824418820c2)] ?_
  decide +kernel

theorem step57544 : Forces 13 101 10 [1,3,0,0,9,2,0,7,0,8,5,6] [] Required := by
  refine collision 4 6 10 12 11 ?_
  decide +kernel

theorem step57545 : Forces 13 101 10 [1,3,0,0,0,2,9,7,0,8,5,6] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step57546 : Forces 13 101 10 [1,3,0,0,0,2,0,7,9,8,5,6] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step26241 : Forces 13 101 9 [1,3,0,0,0,2,0,7,0,8,5,6] [] Required := by
  refine splitGap ?_ step57541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57542⟩, step57543⟩, step57544⟩, True.intro⟩, step57545⟩, True.intro⟩, step57546⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11930 : Forces 13 101 8 [1,3,0,0,0,2,0,7,0,0,5,6] [] Required := by
  refine splitGap ?_ step26235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26236⟩, step26237⟩, step26238⟩, True.intro⟩, step26239⟩, True.intro⟩, step26240⟩, step26241⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11931 : Forces 13 101 8 [1,3,0,0,0,2,0,0,7,0,5,6] [] Required := by
  refine priced 9997 [(444,p 0x64c524caa51cc4cf34618830c2),(223,p 0x64c524aa649cc3cd24418820c2),(222,p 0x64c524aa641cc3cd24418820c2),(222,p 0x64c5249a641cc3cd24418820c2),(222,p 0x5ca52489e39cc3491c318818c2)] ?_
  decide +kernel

theorem step11932 : Forces 13 101 8 [1,3,0,0,0,2,0,0,0,7,5,6] [] Required := by
  refine priced 10000 [(333,p 0x32ba241cc3cd24418820c2),(1000,p 0x2eaa241cc3cd24418820c2),(667,p 0x2e9a241cc3cd1c318818c2)] ?_
  decide +kernel

theorem step5114 : Forces 13 101 7 [1,3,0,0,0,2,0,0,0,0,5,6] [] Required := by
  refine splitGap ?_ step11925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11926⟩, step11927⟩, step11928⟩, True.intro⟩, step11929⟩, step11930⟩, step11931⟩, step11932⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1876 : Forces 13 101 6 [1,3,0,0,0,2,0,0,0,0,5,0] [] Required := by
  refine splitGap ?_ step5106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5107⟩, step5108⟩, step5109⟩, True.intro⟩, step5110⟩, step5111⟩, step5112⟩, step5113⟩, True.intro⟩, step5114⟩
  decide +kernel

theorem step5115 : Forces 13 101 7 [1,3,0,0,0,2,0,0,0,0,0,5] [6] Required := by
  refine priced 18 [(1,p 0x32cb2ca649cc44f2c518828c2),(1,p 0x32cb29a641cc3cd24418820c2),(1,p 0x32ca69a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step5116 : Forces 13 101 7 [1,3,6,0,0,2,0,0,0,0,0,5] [] Required := by
  refine priced 10003 [(420,p 0x1965965524e62268c41862083102),(139,p 0x196595d324e61e68841842082102),(70,p 0x1965755324e61e68841842082102),(140,p 0x1965755120e61e68841842082102),(420,p 0x195d54d120e61a48841842082102),(210,p 0x195d34cf1ce61a2108),(769,p 0x195d344f1ce61a2108),(210,p 0x1955344f1ce61a2108)] ?_
  decide +kernel

theorem step5117 : Forces 13 101 7 [1,3,0,6,0,2,0,0,0,0,0,5] [] Required := by
  refine priced 10002 [(238,p 0x196596572ce626414834618830c2),(119,p 0x1965965524e622414834618830c2),(357,p 0x1965955320e61e314824418820c2),(238,p 0x1965755120e61e314824418820c2),(358,p 0x196574d120e61e314824418820c2)] ?_
  decide +kernel

theorem step5118 : Forces 13 101 7 [1,3,0,0,6,2,0,0,0,0,0,5] [] Required := by
  refine priced 10004 [(682,p 0x1965965528e612728f34618830c2),(27,p 0x1965955120e610728f34618830c2),(157,p 0x196554d120e60e728d1c318818c2),(158,p 0x1965544f1ce60e728b1c318818c2),(183,p 0x32ba689e39cc1c318818c2),(683,p 0x2e5294)] ?_
  decide +kernel

theorem step5119 : Forces 13 101 7 [1,3,0,0,0,2,6,0,0,0,0,5] [] Required := by
  refine priced 9999 [(33,p 0x1965964b41c520c4d13c718838c2),(770,p 0x1965954941c4a0c44f24418820c2),(368,p 0x196594c941c420c3cd24418820c2),(167,p 0x196554c841c420c3cd24418820c2),(167,p 0x1965544841c420c3cb24318818c2),(334,p 0x32ba642103491c318818c2)] ?_
  decide +kernel

theorem step11933 : Forces 13 101 8 [1,3,0,0,0,2,0,6,0,0,0,5] [7] Required := by
  refine priced 18 [(1,p 0x1965931282649cc44f2c518828c2),(1,p 0x1965925282641cc3cd24418820c2),(1,p 0x1965325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step11934 : Forces 13 101 8 [1,3,7,0,0,2,0,6,0,0,0,5] [] Required := by
  refine priced 10003 [(667,p 0xcb2c98941528e62278c41862083102),(666,p 0x32caa4a504483986922106)] ?_
  decide +kernel

theorem step11935 : Forces 13 101 8 [1,3,0,7,0,2,0,6,0,0,0,5] [] Required := by
  refine priced 10002 [(463,p 0xcb2c98941728e622414834618830c2),(463,p 0xcb2b94941320e61e314824418820c2),(93,p 0xcb2b94941120e61e314824418820c2),(92,p 0xcb2b94941120e61a314824418820c2),(93,p 0xcb2a92941120e61a314824418820c2),(185,p 0x2e5294)] ?_
  decide +kernel

theorem step11936 : Forces 13 101 8 [1,3,0,0,7,2,0,6,0,0,0,5] [] Required := by
  refine priced 9997 [(476,p 0xcb2c98941728e614729134618830c2),(238,p 0xcb2c98941524e612729134618830c2),(1429,p 0x64a52818c6)] ?_
  decide +kernel

theorem step11937 : Forces 13 101 8 [1,3,0,0,0,2,7,6,0,0,0,5] [] Required := by
  refine priced 9997 [(46,p 0xcb2c98940c49c624c4d344818840c2),(1019,p 0xcb2b94940949c4a4c44d24418820c2),(185,p 0x6595494a04a4e3cd24418820c2),(648,p 0x32ca64a5034b1c318818c2),(509,p 0x5ca5282108)] ?_
  decide +kernel

theorem step11938 : Forces 13 101 8 [1,3,0,0,0,2,0,6,7,0,0,5] [] Required := by
  refine priced 10004 [(101,p 0xcb2629231482e51cc4d134618830c2),(101,p 0xcb2629231482a49cc4cf34618830c2),(657,p 0xcb2629231482a49cc44d2c518828c2),(202,p 0xcb25a9229482649cc3cd24418820c2),(151,p 0xc5ac39ce2c91c318818c2)] ?_
  decide +kernel

theorem step26242 : Forces 13 101 9 [1,3,0,0,0,2,0,6,0,7,0,5] [8] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f2c518828c2),(1,p 0xc98b51925282641cc3cd24418820c2),(1,p 0xc98b51325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step26243 : Forces 13 101 9 [1,3,8,0,0,2,0,6,0,7,0,5] [] Required := by
  refine priced 10003 [(667,p 0x64c5a8c98941528e62278c41862083102),(666,p 0x19316a2a4a504483986922106)] ?_
  decide +kernel

theorem step26244 : Forces 13 101 9 [1,3,0,8,0,2,0,6,0,7,0,5] [] Required := by
  refine priced 42 [(2,p 0x64c5a8c98941728e622414834618830c2),(1,p 0x64c5a8c94941324e61e394824418820c2),(2,p 0x64c5a8a94941120e61a314824418820c2)] ?_
  decide +kernel

theorem step26245 : Forces 13 101 9 [1,3,0,0,8,2,0,6,0,7,0,5] [] Required := by
  refine priced 9999 [(143,p 0x64c5a8c98941528e612729134618830c2),(428,p 0x64c5a8c98941528e612728f34618830c2),(143,p 0x64c5a8c98941524e612728f34618830c2),(286,p 0x64c5a8a92941120e60e728b1c318818c2),(571,p 0xb5ac18c6),(2572,p 0x5ad6)] ?_
  decide +kernel

theorem step26246 : Forces 13 101 9 [1,3,0,0,0,2,8,6,0,7,0,5] [] Required := by
  refine priced 10003 [(194,p 0x64c5a8c98940c49c624c55134618830c2),(310,p 0x64c5a8c96940a49c524c44d24418820c2),(775,p 0x19316a2a4a503cd24418820c2),(388,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step26247 : Forces 13 101 9 [1,3,0,0,0,2,0,6,8,7,0,5] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682649cc44f2c518828c2),(1,p 0x3262d431692641cc3cd24418820c2),(1,p 0x19316a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step57547 : Forces 13 101 10 [1,3,0,0,0,2,0,6,0,7,8,5] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step57548 : Forces 13 101 10 [1,3,9,0,0,2,0,6,0,7,8,5] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step57549 : Forces 13 101 10 [1,3,0,9,0,2,0,6,0,7,8,5] [] Required := by
  refine priced 9997 [(333,p 0xc98941728e622414834618830c2),(167,p 0xc96941324e622394824418820c2),(833,p 0xb94941120e61e314824418820c2)] ?_
  decide +kernel

theorem step57550 : Forces 13 101 10 [1,3,0,0,9,2,0,6,0,7,8,5] [] Required := by
  refine priced 84 [(2,p 0xc98941528e612729134618830c2),(2,p 0xc98941528e612728f34618830c2),(2,p 0xc98941524e610728f34618830c2),(3,p 0x5494a089073091c318818c2),(1,p 0x94a478e73091c318818c2)] ?_
  decide +kernel

theorem step57551 : Forces 13 101 10 [1,3,0,0,0,2,9,6,0,7,8,5] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step57552 : Forces 13 101 10 [1,3,0,0,0,2,0,6,9,7,8,5] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step26248 : Forces 13 101 9 [1,3,0,0,0,2,0,6,0,7,8,5] [] Required := by
  refine splitGap ?_ step57547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57548⟩, step57549⟩, step57550⟩, True.intro⟩, step57551⟩, True.intro⟩, step57552⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11939 : Forces 13 101 8 [1,3,0,0,0,2,0,6,0,7,0,5] [] Required := by
  refine splitGap ?_ step26242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26243⟩, step26244⟩, step26245⟩, True.intro⟩, step26246⟩, True.intro⟩, step26247⟩, True.intro⟩, step26248⟩, True.intro⟩
  decide +kernel

theorem step26249 : Forces 13 101 9 [1,3,0,0,0,2,0,6,0,0,7,5] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step26250 : Forces 13 101 9 [1,3,8,0,0,2,0,6,0,0,7,5] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step26251 : Forces 13 101 9 [1,3,0,8,0,2,0,6,0,0,7,5] [] Required := by
  refine priced 10002 [(463,p 0x32c98941528e622414834618830c2),(463,p 0x32b94941324e61e314824418820c2),(93,p 0x32b94941120e61e314824418820c2),(92,p 0x32b94941120e61a314824418820c2),(93,p 0x32a92941120e61a314824418820c2)] ?_
  decide +kernel

theorem step26252 : Forces 13 101 9 [1,3,0,0,8,2,0,6,0,0,7,5] [] Required := by
  refine priced 10004 [(667,p 0x32c98941528e612729134618830c2),(333,p 0x195494a078e73091c318818c2),(333,p 0x5c94a478e73091c318818c2)] ?_
  decide +kernel

theorem step26253 : Forces 13 101 9 [1,3,0,0,0,2,8,6,0,0,7,5] [] Required := by
  refine priced 9 [(1,p 0x32b94940949c4a4c44f24418820c2),(1,p 0xba64a503491c318818c2)] ?_
  decide +kernel

theorem step26254 : Forces 13 101 9 [1,3,0,0,0,2,0,6,8,0,7,5] [] Required := by
  refine priced 10000 [(370,p 0x32629231482a51cc4cf34618830c2),(124,p 0x32629231482649cc44d34618830c2),(247,p 0x32629231482649cc44d24418820c2),(123,p 0x32629231482649cc3cd24418820c2),(247,p 0x325a9229482649cc3cd24418820c2)] ?_
  decide +kernel

theorem step57553 : Forces 13 101 10 [1,3,0,0,0,2,0,6,0,8,7,5] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step57554 : Forces 13 101 10 [1,3,9,0,0,2,0,6,0,8,7,5] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step57555 : Forces 13 101 10 [1,3,0,9,0,2,0,6,0,8,7,5] [] Required := by
  refine priced 9997 [(333,p 0xc98941728e622414834618830c2),(167,p 0xc96941324e622394824418820c2),(833,p 0xb94941120e61e314824418820c2)] ?_
  decide +kernel

theorem step109739 : Forces 13 101 11 [1,3,0,0,9,2,0,6,0,8,7,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step109740 : Forces 13 101 11 [1,3,10,0,9,2,0,6,0,8,7,5] [] Required := by
  refine priced 9998 [(588,p 0x64c4a0992730839478c41862083102),(2353,p 0x4a523c73982108),(1765,p 0x4a52)] ?_
  decide +kernel

theorem step109741 : Forces 13 101 11 [1,3,0,10,9,2,0,6,0,8,7,5] [] Required := by
  refine priced 9996 [(313,p 0x64c4a0a92730839441c834618830c2),(312,p 0x64c4a0a92730839441c834518828c2),(312,p 0x64c4a0a90730839441c834518828c2)] ?_
  decide +kernel

theorem step109742 : Forces 13 101 11 [1,3,0,0,9,2,10,6,0,8,7,5] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step109743 : Forces 13 101 11 [1,3,0,0,9,2,0,6,10,8,7,5] [] Required := by
  refine priced 9999 [(128,p 0x1928e614729134618830c2),(513,p 0x1524e612728f34618830c2),(769,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step57556 : Forces 13 101 10 [1,3,0,0,9,2,0,6,0,8,7,5] [] Required := by
  refine splitGap ?_ step109739 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109740⟩, step109741⟩, True.intro⟩, True.intro⟩, step109742⟩, True.intro⟩, step109743⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57557 : Forces 13 101 10 [1,3,0,0,0,2,9,6,0,8,7,5] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step57558 : Forces 13 101 10 [1,3,0,0,0,2,0,6,9,8,7,5] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step26255 : Forces 13 101 9 [1,3,0,0,0,2,0,6,0,8,7,5] [] Required := by
  refine splitGap ?_ step57553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57554⟩, step57555⟩, step57556⟩, True.intro⟩, step57557⟩, True.intro⟩, step57558⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11940 : Forces 13 101 8 [1,3,0,0,0,2,0,6,0,0,7,5] [] Required := by
  refine splitGap ?_ step26249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26250⟩, step26251⟩, step26252⟩, True.intro⟩, step26253⟩, True.intro⟩, step26254⟩, step26255⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5120 : Forces 13 101 7 [1,3,0,0,0,2,0,6,0,0,0,5] [] Required := by
  refine splitGap ?_ step11933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11934⟩, step11935⟩, step11936⟩, True.intro⟩, step11937⟩, True.intro⟩, step11938⟩, step11939⟩, step11940⟩, True.intro⟩
  decide +kernel

theorem step5121 : Forces 13 101 7 [1,3,0,0,0,2,0,0,6,0,0,5] [] Required := by
  refine priced 9997 [(444,p 0x1964c524caa51cc4cf34618830c2),(334,p 0x1964c524aa649cc3cd24418820c2),(111,p 0x1964c524aa641cc3cd24418820c2),(111,p 0x1964c5249a641cc3cd24418820c2),(111,p 0x1964c5249a241cc3cd24418820c2),(222,p 0x195ca52489e39cc3491c318818c2)] ?_
  decide +kernel

theorem step11941 : Forces 13 101 8 [1,3,0,0,0,2,0,0,0,6,0,5] [7] Required := by
  refine priced 18 [(1,p 0x19316a32ca649cc44f2c518828c2),(1,p 0x19316a329a641cc3cd24418820c2),(1,p 0x19316a269a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step11942 : Forces 13 101 8 [1,3,7,0,0,2,0,0,0,6,0,5] [] Required := by
  refine priced 10000 [(324,p 0xc98b51965528e62278c41862083102),(217,p 0xc98b5195d120e61e68841842082102),(324,p 0xc98b51755120e61e68841842082102),(54,p 0xc98b5154d120e61e68841842082102),(324,p 0xc98b5154d120e61e48841842082102),(919,p 0xc96b51544f1ce61a2108)] ?_
  decide +kernel

theorem step11943 : Forces 13 101 8 [1,3,0,7,0,2,0,0,0,6,0,5] [] Required := by
  refine priced 10004 [(88,p 0xc98b51965930e62a494834618830c2),(263,p 0xc98b51965528e622414834618830c2),(351,p 0xc98b51955320e61e314824418820c2),(263,p 0xc98b51755120e61e314824418820c2),(351,p 0xc98b5174d120e61e314824418820c2)] ?_
  decide +kernel

theorem step11944 : Forces 13 101 8 [1,3,0,0,7,2,0,0,0,6,0,5] [] Required := by
  refine priced 10003 [(741,p 0xc98b51965528e612728f34618830c2),(370,p 0xc98b51344f1ce60e72891c318818c2)] ?_
  decide +kernel

theorem step11945 : Forces 13 101 8 [1,3,0,0,0,2,7,0,0,6,0,5] [] Required := by
  refine priced 10001 [(819,p 0xc98b51954941c4a0c44f24418820c2),(117,p 0xc98b5194c941c420c3cd24418820c2),(526,p 0xc98b5174c841c420c3cd24418820c2),(175,p 0xc98b51544841c420c3c91c318818c2),(59,p 0x19316a2a42103c91c318818c2),(175,p 0x19316a2642103491c318818c2)] ?_
  decide +kernel

theorem step26256 : Forces 13 101 9 [1,3,0,0,0,2,0,7,0,6,0,5] [8] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f2c518828c2),(1,p 0xc98b51925282641cc3cd24418820c2),(1,p 0xc98b51325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step26257 : Forces 13 101 9 [1,3,8,0,0,2,0,7,0,6,0,5] [] Required := by
  refine priced 10003 [(667,p 0x64c5a8c98941528e62278c41862083102),(666,p 0x19316a2a4a504483986922106)] ?_
  decide +kernel

theorem step26258 : Forces 13 101 9 [1,3,0,8,0,2,0,7,0,6,0,5] [] Required := by
  refine priced 42 [(2,p 0x64c5a8c98941728e622414834618830c2),(1,p 0x64c5a8c94941324e61e394824418820c2),(2,p 0x64c5a8a94941120e61a314824418820c2)] ?_
  decide +kernel

theorem step26259 : Forces 13 101 9 [1,3,0,0,8,2,0,7,0,6,0,5] [] Required := by
  refine priced 9999 [(143,p 0x64c5a8c98941528e612729134618830c2),(428,p 0x64c5a8c98941528e612728f34618830c2),(143,p 0x64c5a8c98941524e612728f34618830c2),(286,p 0x64c5a8a92941120e60e728b1c318818c2),(571,p 0xb5ac18c6),(2572,p 0x5ad6)] ?_
  decide +kernel

theorem step26260 : Forces 13 101 9 [1,3,0,0,0,2,8,7,0,6,0,5] [] Required := by
  refine priced 10003 [(194,p 0x64c5a8c98940c49c624c55134618830c2),(310,p 0x64c5a8c96940a49c524c44d24418820c2),(775,p 0x19316a2a4a503cd24418820c2),(388,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step26261 : Forces 13 101 9 [1,3,0,0,0,2,0,7,8,6,0,5] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682649cc44f2c518828c2),(1,p 0x3262d431692641cc3cd24418820c2),(1,p 0x19316a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step57559 : Forces 13 101 10 [1,3,0,0,0,2,0,7,0,6,8,5] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step57560 : Forces 13 101 10 [1,3,9,0,0,2,0,7,0,6,8,5] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step57561 : Forces 13 101 10 [1,3,0,9,0,2,0,7,0,6,8,5] [] Required := by
  refine priced 9997 [(333,p 0xc98941728e622414834618830c2),(167,p 0xc96941324e622394824418820c2),(833,p 0xb94941120e61e314824418820c2)] ?_
  decide +kernel

theorem step57562 : Forces 13 101 10 [1,3,0,0,9,2,0,7,0,6,8,5] [] Required := by
  refine priced 84 [(2,p 0xc98941528e612729134618830c2),(2,p 0xc98941528e612728f34618830c2),(2,p 0xc98941524e610728f34618830c2),(3,p 0x5494a089073091c318818c2),(1,p 0x94a478e73091c318818c2)] ?_
  decide +kernel

theorem step57563 : Forces 13 101 10 [1,3,0,0,0,2,9,7,0,6,8,5] [] Required := by
  refine priced 9999 [(392,p 0xc98940c49c5a4c4d13c618830c2),(588,p 0x2e52503cd24418820c2),(196,p 0x2a4a5034924318818c2),(197,p 0x4a523491c318818c2)] ?_
  decide +kernel

theorem step57564 : Forces 13 101 10 [1,3,0,0,0,2,0,7,9,6,8,5] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step26262 : Forces 13 101 9 [1,3,0,0,0,2,0,7,0,6,8,5] [] Required := by
  refine splitGap ?_ step57559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57560⟩, step57561⟩, step57562⟩, True.intro⟩, step57563⟩, True.intro⟩, step57564⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11946 : Forces 13 101 8 [1,3,0,0,0,2,0,7,0,6,0,5] [] Required := by
  refine splitGap ?_ step26256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26257⟩, step26258⟩, step26259⟩, True.intro⟩, step26260⟩, True.intro⟩, step26261⟩, True.intro⟩, step26262⟩, True.intro⟩
  decide +kernel

theorem step11947 : Forces 13 101 8 [1,3,0,0,0,2,0,0,7,6,0,5] [] Required := by
  refine priced 6 [(1,p 0xc98b50c5a4aa641cc3cd24418820c2)] ?_
  decide +kernel

theorem step26263 : Forces 13 101 9 [1,3,0,0,0,2,0,0,0,6,7,5] [8] Required := by
  refine priced 18 [(1,p 0x32ca649cc44f2c518828c2),(1,p 0x329a641cc3cd24418820c2),(1,p 0x269a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step26264 : Forces 13 101 9 [1,3,8,0,0,2,0,0,0,6,7,5] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step26265 : Forces 13 101 9 [1,3,0,8,0,2,0,0,0,6,7,5] [] Required := by
  refine priced 10003 [(278,p 0x1965728e622414834618830c2),(139,p 0x195d324e622394824418820c2),(277,p 0x1955120e61e394824418820c2),(695,p 0x1755120e61e314824418820c2)] ?_
  decide +kernel

theorem step26266 : Forces 13 101 9 [1,3,0,0,8,2,0,0,0,6,7,5] [] Required := by
  refine priced 10003 [(426,p 0x1965524e610728f34618830c2),(638,p 0x1755120e60e728d24318818c2),(425,p 0x174d120e60e728d24318818c2),(213,p 0xaa278e73091c318818c2)] ?_
  decide +kernel

theorem step26267 : Forces 13 101 9 [1,3,0,0,0,2,8,0,0,6,7,5] [] Required := by
  refine priced 10001 [(556,p 0x1954941c4a0c44f24418820c2),(277,p 0x194c941c420c3cd24418820c2),(417,p 0x174c841c420c3cd24418820c2),(417,p 0x174c841c420c3cd24318818c2),(277,p 0x1544841c420c3491c318818c2)] ?_
  decide +kernel

theorem step57565 : Forces 13 101 10 [1,3,0,0,0,2,0,8,0,6,7,5] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step57566 : Forces 13 101 10 [1,3,9,0,0,2,0,8,0,6,7,5] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step57567 : Forces 13 101 10 [1,3,0,9,0,2,0,8,0,6,7,5] [] Required := by
  refine priced 9997 [(333,p 0xc98941728e622414834618830c2),(167,p 0xc96941324e622394824418820c2),(833,p 0xb94941120e61e314824418820c2)] ?_
  decide +kernel

theorem step109744 : Forces 13 101 11 [1,3,0,0,9,2,0,8,0,6,7,5] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step109745 : Forces 13 101 11 [1,3,10,0,9,2,0,8,0,6,7,5] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step109746 : Forces 13 101 11 [1,3,0,10,9,2,0,8,0,6,7,5] [] Required := by
  refine priced 12 [(1,p 0x64c4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step109747 : Forces 13 101 11 [1,3,0,0,9,2,10,8,0,6,7,5] [] Required := by
  refine collision 5 7 10 12 12 ?_
  decide +kernel

theorem step109748 : Forces 13 101 11 [1,3,0,0,9,2,0,8,10,6,7,5] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step57568 : Forces 13 101 10 [1,3,0,0,9,2,0,8,0,6,7,5] [] Required := by
  refine splitGap ?_ step109744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109745⟩, step109746⟩, True.intro⟩, True.intro⟩, step109747⟩, True.intro⟩, step109748⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57569 : Forces 13 101 10 [1,3,0,0,0,2,9,8,0,6,7,5] [] Required := by
  refine priced 16 [(1,p 0xc96940949c4a4c44f24418820c2),(1,p 0x2a4a503cd24318818c2),(2,p 0x52523491c318818c2)] ?_
  decide +kernel

theorem step57570 : Forces 13 101 10 [1,3,0,0,0,2,0,8,9,6,7,5] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step26268 : Forces 13 101 9 [1,3,0,0,0,2,0,8,0,6,7,5] [] Required := by
  refine splitGap ?_ step57565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57566⟩, step57567⟩, step57568⟩, True.intro⟩, step57569⟩, True.intro⟩, step57570⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26269 : Forces 13 101 9 [1,3,0,0,0,2,0,0,8,6,7,5] [] Required := by
  refine priced 9997 [(45,p 0xcae59cc4d13c618830c2),(128,p 0xcae59cc45134618830c2),(45,p 0xcaa51cc44f34618830c2),(21,p 0xca241cc44f34418820c2),(12,p 0xca241cc44d24418820c2),(145,p 0xca241cc3cd24418820c2),(762,p 0xaa241cc3cd24418820c2),(21,p 0xaa241cc3cd24318818c2),(157,p 0xaa241cc3cd1c318818c2),(20,p 0x9a241cc3cd1c318818c2),(140,p 0x8a241cc3cd1c318818c2),(66,p 0x8a241cc3491c318818c2),(140,p 0x89e39cc3491c318818c2)] ?_
  decide +kernel

theorem step11948 : Forces 13 101 8 [1,3,0,0,0,2,0,0,0,6,7,5] [] Required := by
  refine splitGap ?_ step26263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26264⟩, step26265⟩, step26266⟩, True.intro⟩, step26267⟩, step26268⟩, step26269⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5122 : Forces 13 101 7 [1,3,0,0,0,2,0,0,0,6,0,5] [] Required := by
  refine splitGap ?_ step11941 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step11942⟩, step11943⟩, step11944⟩, True.intro⟩, step11945⟩, step11946⟩, step11947⟩, True.intro⟩, step11948⟩, True.intro⟩
  decide +kernel

end Pure13L101
