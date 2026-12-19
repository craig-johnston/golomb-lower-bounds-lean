import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step12198 : Forces 13 101 8 [1,5,0,0,0,2,0,0,4,0,0,3] [7] Required := by
  refine priced 18 [(1,p 0x1964c524ca649cc44f2c518828c2),(1,p 0x1964c5249a641cc3cd24418820c2),(1,p 0x64c5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step12199 : Forces 13 101 8 [1,5,7,0,0,2,0,0,4,0,0,3] [] Required := by
  refine priced 9 [(1,p 0xcb2629255324e61e68c41842082102),(1,p 0xcaa52924cf1ce61a2108)] ?_
  decide +kernel

theorem step12200 : Forces 13 101 8 [1,5,0,7,0,2,0,0,4,0,0,3] [] Required := by
  refine priced 8 [(1,p 0xcb262925d324e61e394834418820c2)] ?_
  decide +kernel

theorem step12201 : Forces 13 101 8 [1,5,0,0,7,2,0,0,4,0,0,3] [] Required := by
  refine priced 10002 [(263,p 0xcb2629265528e612728f3c618830c2),(439,p 0xcb2629265528e612728f34618830c2),(87,p 0xcb262924cf1ce60e728d1c318818c2),(351,p 0xcb25a924cf1ce60e72891c318818c2)] ?_
  decide +kernel

theorem step12202 : Forces 13 101 8 [1,5,0,0,0,2,7,0,4,0,0,3] [] Required := by
  refine priced 10000 [(102,p 0xcb2629264c41c620c5533c718838c2),(40,p 0xcb2629264a41c520c4cf3c618830c2),(163,p 0xcb262924c941c4a0c3cf24418820c2),(1077,p 0xcb262924c941c4a0c3cd24418820c2),(488,p 0xc94a50629418c6),(20,p 0x18b58529418c6)] ?_
  decide +kernel

theorem step12203 : Forces 13 101 8 [1,5,0,0,0,2,0,7,4,0,0,3] [] Required := by
  refine priced 8 [(1,p 0xcb262922d482649cc44d34418820c2)] ?_
  decide +kernel

theorem step12204 : Forces 13 101 8 [1,5,0,0,0,2,0,0,4,7,0,3] [] Required := by
  refine priced 10005 [(233,p 0xc98b50c5a4caa51cc4cf34618830c2),(465,p 0xc98b50c5a4aa641cc3cd24418820c2),(407,p 0xc98b50c5a4aa241cc3cd24418820c2),(407,p 0xc98b50c5a4aa241cc3cd24318818c2),(116,p 0x64c5a889e39cc3c91c318818c2)] ?_
  decide +kernel

theorem step26749 : Forces 13 101 9 [1,5,0,0,0,2,0,0,4,0,7,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f2c518828c2),(1,p 0x64c5249a641cc3cd24418820c2),(1,p 0xc5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step58254 : Forces 13 101 10 [1,5,8,0,0,2,0,0,4,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step58255 : Forces 13 101 10 [1,5,8,9,0,2,0,0,4,0,7,3] [] Required := by
  refine priced 7 [(1,p 0x64c524aa649cc3c62903146)] ?_
  decide +kernel

theorem step58256 : Forces 13 101 10 [1,5,8,0,9,2,0,0,4,0,7,3] [] Required := by
  refine priced 16 [(1,p 0x19314932992730939478c41862083102),(2,p 0xb94a4933c73982108),(1,p 0x14a5113c73982108)] ?_
  decide +kernel

theorem step58257 : Forces 13 101 10 [1,5,8,0,0,2,9,0,4,0,7,3] [] Required := by
  refine priced 10002 [(1429,p 0x193149264a0e25061e68841842082102),(1428,p 0x529421081a2108)] ?_
  decide +kernel

theorem step58258 : Forces 13 101 10 [1,5,8,0,0,2,0,9,4,0,7,3] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step58259 : Forces 13 101 10 [1,5,8,0,0,2,0,0,4,9,7,3] [] Required := by
  refine collision 1 3 8 10 13 ?_
  decide +kernel

theorem step26750 : Forces 13 101 9 [1,5,8,0,0,2,0,0,4,0,7,3] [] Required := by
  refine splitGap ?_ step58254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step58255⟩, step58256⟩, True.intro⟩, step58257⟩, step58258⟩, True.intro⟩, step58259⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step58260 : Forces 13 101 10 [1,5,0,8,0,2,0,0,4,0,7,3] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step58261 : Forces 13 101 10 [1,5,9,8,0,2,0,0,4,0,7,3] [] Required := by
  refine priced 7 [(1,p 0x64c524aa649cc3c62903146)] ?_
  decide +kernel

theorem step58262 : Forces 13 101 10 [1,5,0,8,9,2,0,0,4,0,7,3] [] Required := by
  refine priced 10002 [(556,p 0x19314932a94730939441c83c618830c2),(185,p 0x19314932992730839439c834618830c2),(92,p 0x19314926890730739439c824418820c2),(1667,p 0x5294)] ?_
  decide +kernel

theorem step58263 : Forces 13 101 10 [1,5,0,8,0,2,9,0,4,0,7,3] [] Required := by
  refine priced 13 [(1,p 0x1931492a4a0e25061e39482c418820c2),(1,p 0x193149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step58264 : Forces 13 101 10 [1,5,0,8,0,2,0,9,4,0,7,3] [] Required := by
  refine priced 10003 [(556,p 0x19314918a41528e622394834618830c2),(555,p 0x19314914a41324e61e314824418820c2)] ?_
  decide +kernel

theorem step58265 : Forces 13 101 10 [1,5,0,8,0,2,0,0,4,9,7,3] [] Required := by
  refine priced 10000 [(645,p 0x5d320e61e394824418820c2),(968,p 0x55120e61e314824418820c2),(322,p 0x99e39cc34629018c6)] ?_
  decide +kernel

theorem step26751 : Forces 13 101 9 [1,5,0,8,0,2,0,0,4,0,7,3] [] Required := by
  refine splitGap ?_ step58260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step58261⟩, True.intro⟩, step58262⟩, True.intro⟩, step58263⟩, step58264⟩, True.intro⟩, step58265⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26752 : Forces 13 101 9 [1,5,0,0,8,2,0,0,4,0,7,3] [] Required := by
  refine collision 4 6 10 12 10 ?_
  decide +kernel

theorem step26753 : Forces 13 101 9 [1,5,0,0,0,2,8,0,4,0,7,3] [] Required := by
  refine collision 5 7 10 12 10 ?_
  decide +kernel

theorem step26754 : Forces 13 101 9 [1,5,0,0,0,2,0,8,4,0,7,3] [] Required := by
  refine priced 10002 [(526,p 0x32629231482a51cc4cf34618830c2),(527,p 0x3262922d482649cc3cd24418820c2)] ?_
  decide +kernel

theorem step26755 : Forces 13 101 9 [1,5,0,0,0,2,0,0,4,8,7,3] [] Required := by
  refine priced 9999 [(682,p 0xaa641cc3cd24418820c2),(227,p 0xaa241cc3cd24418820c2),(682,p 0xaa241cc3cd24318818c2),(227,p 0xaa239cc3cd24318818c2),(227,p 0x99e39cc34d24318818c2)] ?_
  decide +kernel

theorem step12205 : Forces 13 101 8 [1,5,0,0,0,2,0,0,4,0,7,3] [] Required := by
  refine splitGap ?_ step26749 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26750⟩, step26751⟩, step26752⟩, True.intro⟩, step26753⟩, step26754⟩, True.intro⟩, step26755⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5330 : Forces 13 101 7 [1,5,0,0,0,2,0,0,4,0,0,3] [] Required := by
  refine splitGap ?_ step12198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12199⟩, step12200⟩, step12201⟩, True.intro⟩, step12202⟩, step12203⟩, True.intro⟩, step12204⟩, step12205⟩, True.intro⟩
  decide +kernel

theorem step1989 : Forces 13 101 6 [1,5,0,0,0,2,0,0,4,0,0,3] [] Required := by
  refine advance 0 2 ?_ step5330
  decide +kernel

theorem step5331 : Forces 13 101 7 [1,0,5,0,0,2,0,0,4,0,0,3] [6] Required := by
  refine priced 18 [(1,p 0x1964c524ca649cc44f1483162882),(1,p 0x1964c5249a641cc3cd1083122082),(1,p 0x19314a2688e730d14840e1882)] ?_
  decide +kernel

theorem step5332 : Forces 13 101 7 [1,6,5,0,0,2,0,0,4,0,0,3] [] Required := by
  refine priced 2 [(1,p 0x32a94a4933c73986922106)] ?_
  decide +kernel

theorem step5333 : Forces 13 101 7 [1,0,5,6,0,2,0,0,4,0,0,3] [] Required := by
  refine priced 10002 [(153,p 0xcb262925d324e62641481ca31a3082),(561,p 0xcb262925d324e61e314818a3122082),(153,p 0xcb2629255324e61e314818a3122082),(409,p 0x659314926990730f18a4122082),(255,p 0x195ca52499e39cc18a5122082),(102,p 0x62d64cf1ce60a1082)] ?_
  decide +kernel

theorem step5334 : Forces 13 101 7 [1,0,5,0,6,2,0,0,4,0,0,3] [] Required := by
  refine priced 10000 [(120,p 0xcb2629265524e612728f1c831a3082),(221,p 0xcb2629265524e612728f18831a3082),(221,p 0xcb2629265324e612728f18831a3082),(101,p 0xcb2629265324e612728d1883122082),(120,p 0xcb262925d324e612728d1883122082),(402,p 0xcb25a924cf1ce60e728910830e1882),(361,p 0xcaa529244f1ce60e1882)] ?_
  decide +kernel

theorem step5335 : Forces 13 101 7 [1,0,5,0,0,2,6,0,4,0,0,3] [] Required := by
  refine priced 10005 [(68,p 0xcb2629264c41c620c54f1c831e3882),(405,p 0xcb262924c941c4a0c44d1883122082),(946,p 0xcb262924c941c4a0c3cd1083122082),(270,p 0x195ca52442101ca50e1882)] ?_
  decide +kernel

theorem step5336 : Forces 13 101 7 [1,0,5,0,0,2,0,6,4,0,0,3] [] Required := by
  refine priced 10003 [(308,p 0xcb2629231482a49cc4cd18831a3082),(69,p 0xcb2629231482a49cc4cd1883122082),(308,p 0xcb2629231482a49cc44d1883122082),(377,p 0xcb262922d482649cc3cd1883122082),(137,p 0x19294a2649cc34910830e1882),(924,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step5337 : Forces 13 101 7 [1,0,5,0,0,2,0,0,4,6,0,3] [] Required := by
  refine priced 9999 [(325,p 0xc98b50c5a4caa51cc4cf1c831a3082),(208,p 0xc98b50c5a4aaa49cc44d1883122082),(443,p 0xc98b50c5a4aa641cc3cd1083122082),(40,p 0xc98b50c5a4a9e39cc3c910830e1882),(79,p 0xc98b50c5a4a9e39cc34910830e1882),(443,p 0xc98b50c5a499e39cc34910830e1882),(40,p 0x192d6a1e39cc18a50e1882)] ?_
  decide +kernel

theorem step12206 : Forces 13 101 8 [1,0,5,0,0,2,0,0,4,0,6,3] [7] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f1483162882),(1,p 0x64c5249a641cc3cd1083122082),(1,p 0x314a2688e730d14840e1882)] ?_
  decide +kernel

theorem step12207 : Forces 13 101 8 [1,7,5,0,0,2,0,0,4,0,6,3] [] Required := by
  refine priced 11 [(1,p 0x32629255324e61e68c41842082102),(1,p 0xb94a4933c73986922106),(1,p 0x52944cf1ce61a2108)] ?_
  decide +kernel

theorem step12208 : Forces 13 101 8 [1,0,5,7,0,2,0,0,4,0,6,3] [] Required := by
  refine priced 7 [(1,p 0x32629255324e61e314818a3122082)] ?_
  decide +kernel

theorem step12209 : Forces 13 101 8 [1,0,5,0,7,2,0,0,4,0,6,3] [] Required := by
  refine collision 4 6 10 12 9 ?_
  decide +kernel

theorem step12210 : Forces 13 101 8 [1,0,5,0,0,2,7,0,4,0,6,3] [] Required := by
  refine collision 5 7 10 12 9 ?_
  decide +kernel

theorem step12211 : Forces 13 101 8 [1,0,5,0,0,2,0,7,4,0,6,3] [] Required := by
  refine priced 9999 [(270,p 0x32629231482a49cc4d11c831a3082),(811,p 0x32629231482649cc44d1483122082),(270,p 0x10840a1082),(946,p 0xa1082)] ?_
  decide +kernel

theorem step12212 : Forces 13 101 8 [1,0,5,0,0,2,0,0,4,7,6,3] [] Required := by
  refine priced 9997 [(45,p 0xcae59cc4d11c831a3082),(128,p 0xcae59cc45118831a3082),(45,p 0xcaa51cc44f18831a3082),(21,p 0xca241cc44f1883122082),(12,p 0xca241cc44d1083122082),(145,p 0xca241cc3cd1083122082),(762,p 0xaa241cc3cd1083122082),(21,p 0xaa241cc3cd10830e1882),(157,p 0x2a890730f18840e1882),(20,p 0x26890730f18840e1882),(140,p 0x22890730f18840e1882),(66,p 0x22890730d10840e1882),(140,p 0x2278e730d10840e1882)] ?_
  decide +kernel

theorem step5338 : Forces 13 101 7 [1,0,5,0,0,2,0,0,4,0,6,3] [] Required := by
  refine splitGap ?_ step12206 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step12207⟩, True.intro⟩, step12208⟩, step12209⟩, True.intro⟩, step12210⟩, step12211⟩, True.intro⟩, step12212⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1990 : Forces 13 101 6 [1,0,5,0,0,2,0,0,4,0,0,3] [] Required := by
  refine splitGap ?_ step5331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step5332⟩, True.intro⟩, step5333⟩, step5334⟩, True.intro⟩, step5335⟩, step5336⟩, True.intro⟩, step5337⟩, step5338⟩, True.intro⟩
  decide +kernel

theorem step1991 : Forces 13 101 6 [1,0,0,5,0,2,0,0,4,0,0,3] [] Required := by
  refine priced 10001 [(417,p 0x1964c524ca649cc3c72906962082),(416,p 0x1964c524ba649cc3c72906922082),(417,p 0x1964c524aa649cc3c72905922082),(1042,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step1992 : Forces 13 101 6 [1,0,0,0,5,2,0,0,4,0,0,3] [] Required := by
  refine priced 10003 [(674,p 0x1964c524caa51cc24e51e69a3082),(77,p 0x1964c524aa649cc20e51a48e1882),(311,p 0x1964c52499e39cc1ce51a38e1882),(182,p 0x3252943c739838a1082),(492,p 0xc5ac38a1082),(181,p 0x316b0a1082)] ?_
  decide +kernel

theorem step1993 : Forces 13 101 6 [1,0,0,0,0,2,5,0,4,0,0,3] [] Required := by
  refine priced 250 [(4,p 0x1964c524c98838c418ba679e3882),(3,p 0x1964c524c98838c418a9e79e3882),(2,p 0x1964c524992838941879a4922082),(18,p 0x1964c524992838841879a4922082),(2,p 0x1964c52499283884187964922082),(2,p 0xc94a50629438a1082),(11,p 0xc5ac38a1082),(2,p 0x316b0a1082)] ?_
  decide +kernel

theorem step1994 : Forces 13 101 6 [1,0,0,0,0,2,0,5,4,0,0,3] [] Required := by
  refine priced 10002 [(128,p 0x1964c524629054939899a69a3082),(769,p 0x1964c52462904c939899a6922082),(129,p 0x1964c52462904c939889a5922082),(128,p 0x1964a52452904c939869a4922082),(641,p 0x316b1238a1082)] ?_
  decide +kernel

theorem step1995 : Forces 13 101 6 [1,0,0,0,0,2,0,0,4,5,0,3] [] Required := by
  refine priced 9999 [(241,p 0x19316a18b49954a39899e69a3082),(60,p 0x19316a18b49954939879a4922082),(301,p 0x19316a18b49554939879a4922082),(61,p 0x19316a18b4954c939879a4922082),(361,p 0x19316a18b4954c839879a4922082),(181,p 0x19316a18b4953c739879a48e1882),(361,p 0x19316a18b4933c739879a48e1882)] ?_
  decide +kernel

end Pure13L101
