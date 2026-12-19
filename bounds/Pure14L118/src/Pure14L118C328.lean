import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7921 : Forces 14 118 9 [1,3,0,0,0,7,0,0,5,0,6,0,2] [8] Required := by
  refine priced 58 [(4,p 0x366b166cd524baa49cc44f34518828c2),(2,p 0x366b166ca524aa641cc3cd24418820c2),(2,p 0xd9ac58a5289a239cc3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step7922 : Forces 14 118 9 [1,3,8,0,0,7,0,0,5,0,6,0,2] [] Required := by
  refine priced 10000 [(446,p 0x1b358b366a925d524e62678c41862083102),(45,p 0x1b358b366a925d324e61e68c41862083102),(45,p 0x1b358b2e5a924d320e61e58841842082102),(44,p 0x1b358b2e5a924d320e61a58841842082102),(90,p 0x1b358b2e52924d11ce61a58841842082102),(44,p 0x1b358b2e52924d11ce61a48841842082102),(1295,p 0x6cd62cb94a4934473986922106)] ?_
  decide +kernel

theorem step16295 : Forces 14 118 10 [1,3,0,8,0,7,0,0,5,0,6,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b366a925d524e622394834518828c2),(2,p 0x1b358b36529255320e61e314824418820c2),(2,p 0x1b358b14a513447398314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step16296 : Forces 14 118 10 [1,3,9,8,0,7,0,0,5,0,6,0,2] [] Required := by
  refine priced 10002 [(517,p 0xd9ac59b35492ea9273111ca40c51852882942),(62,p 0xd9ac59b2d492a99073111ca40a51852882942),(27,p 0xd9ac59b2d492a990730f18a40a51852882942),(418,p 0x1b358b365a9255320e61e3148),(27,p 0x1b358b365a924d31ce61e3148),(10,p 0x6cd62c62944d11ce61a3148),(99,p 0x6cd62c5a944d11ce61a2948),(275,p 0x1b358b14a513447398314a),(89,p 0x6cd62c52944c839c314a),(10,p 0x6cd62c529444839c294a),(179,p 0x366b1644739c294a)] ?_
  decide +kernel

theorem step16297 : Forces 14 118 10 [1,3,0,8,9,7,0,0,5,0,6,0,2] [] Required := by
  refine priced 10006 [(313,p 0xd9ac59b35492ea92730839439c834618830c2),(312,p 0xd9ac59b35492ea92730839439c834518828c2),(313,p 0xd9ac59b35492e992730839439c834518828c2)] ?_
  decide +kernel

theorem step30070 : Forces 14 118 11 [1,3,0,8,0,7,9,0,5,0,6,0,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ac59b35492e520e250622394834518828c2),(2,p 0xd9ac59b29492a4a0e21061e314824418820c2),(2,p 0x6cd62c52944c841c314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step30071 : Forces 14 118 11 [1,3,10,8,0,7,9,0,5,0,6,0,2] [] Required := by
  refine priced 10000 [(593,p 0x6cd62cd9aa49725071283111ca40a51852882942),(85,p 0x1b358b365a925c941c4a0c3c62902946),(169,p 0xd9ac59b2d492a4a0e25061e3148),(170,p 0xd9ac59b2d49264a0e21061e3148),(593,p 0x1b358b16a51321071a2948),(85,p 0xd9ac589420294a)] ?_
  decide +kernel

theorem step30072 : Forces 14 118 11 [1,3,0,8,10,7,9,0,5,0,6,0,2] [] Required := by
  refine priced 10002 [(80,p 0x366b166cd524d9483894184a0a34618830c2),(16,p 0x366b166cd524b9483894184a0a34618830c2),(605,p 0x366b166cd524b948389418420a34518828c2),(127,p 0x1b358b36629254941c4a0c2c418820c2),(159,p 0x1b358b325a924c941c4a0c24418820c2),(32,p 0xd9ac5952949264a0e24418820c2),(255,p 0x366b16294a26420e1c318818c2),(1401,p 0x6318)] ?_
  decide +kernel

theorem step30073 : Forces 14 118 11 [1,3,0,8,0,7,9,10,5,0,6,0,2] [] Required := by
  refine priced 9996 [(333,p 0x6cd62cd9aa48d5205a8e294626414834618830c2),(667,p 0x1b358b325a9229481e314824418820c2),(333,p 0xd9ac59729491e314824418820c2)] ?_
  decide +kernel

theorem step30074 : Forces 14 118 11 [1,3,0,8,0,7,9,0,5,10,6,0,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step30075 : Forces 14 118 11 [1,3,0,8,0,7,9,0,5,0,6,10,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step16298 : Forces 14 118 10 [1,3,0,8,0,7,9,0,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step30070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30071⟩, True.intro⟩, step30072⟩, True.intro⟩, True.intro⟩, step30073⟩, True.intro⟩, step30074⟩, True.intro⟩, step30075⟩, True.intro⟩
  decide +kernel

theorem step16299 : Forces 14 118 10 [1,3,0,8,0,7,0,9,5,0,6,0,2] [] Required := by
  refine priced 42 [(1,p 0xd9ac59b35491aa41728e626414834618830c2),(1,p 0xd9ac59b35491aa41724e626414834618830c2),(1,p 0xd9ac5972d4914a41320e61a314824418820c2),(2,p 0x6cd62cb96a49320e61a314824418820c2)] ?_
  decide +kernel

theorem step16300 : Forces 14 118 10 [1,3,0,8,0,7,0,0,5,9,6,0,2] [] Required := by
  refine priced 58 [(4,p 0xd9ac58d6286b125d524e622394834518828c2),(2,p 0x6cd62c6b1455320e61e314824418820c2),(2,p 0xd9ac593447398314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step30076 : Forces 14 118 11 [1,3,0,8,0,7,0,0,5,0,6,9,2] [10] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step30077 : Forces 14 118 11 [1,3,10,8,0,7,0,0,5,0,6,9,2] [] Required := by
  refine priced 10001 [(1429,p 0x2e52924d11ce61a2948),(2857,p 0xa94a4933c7398314a)] ?_
  decide +kernel

theorem step30078 : Forces 14 118 11 [1,3,0,8,10,7,0,0,5,0,6,9,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step30079 : Forces 14 118 11 [1,3,0,8,0,7,10,0,5,0,6,9,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step30080 : Forces 14 118 11 [1,3,0,8,0,7,0,10,5,0,6,9,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step30081 : Forces 14 118 11 [1,3,0,8,0,7,0,0,5,10,6,9,2] [] Required := by
  refine collision 8 10 10 12 15 ?_
  decide +kernel

theorem step16301 : Forces 14 118 10 [1,3,0,8,0,7,0,0,5,0,6,9,2] [] Required := by
  refine splitGap ?_ step30076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30077⟩, True.intro⟩, step30078⟩, True.intro⟩, step30079⟩, step30080⟩, True.intro⟩, step30081⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7923 : Forces 14 118 9 [1,3,0,8,0,7,0,0,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step16295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16296⟩, True.intro⟩, step16297⟩, True.intro⟩, step16298⟩, step16299⟩, True.intro⟩, step16300⟩, True.intro⟩, step16301⟩, True.intro⟩
  decide +kernel

theorem step16302 : Forces 14 118 10 [1,3,0,0,8,7,0,0,5,0,6,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b366a925d524e610728f34518828c2),(2,p 0x1b358b36529255320e60e728d24418820c2),(2,p 0x366b16294a2688e73091c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step16303 : Forces 14 118 10 [1,3,9,0,8,7,0,0,5,0,6,0,2] [] Required := by
  refine priced 10004 [(172,p 0xd9ac59b354936a92730939478c41862083102),(518,p 0xd9ac59b35492ea92730939478c41862083102),(517,p 0xd9ac59729492678e73073942108),(345,p 0x1b358b14a5133c73982108),(172,p 0x6cd62c52944c739c2108)] ?_
  decide +kernel

theorem step16304 : Forces 14 118 10 [1,3,0,9,8,7,0,0,5,0,6,0,2] [] Required := by
  refine priced 10006 [(313,p 0xd9ac59b35492ea92730839439c834618830c2),(312,p 0xd9ac59b35492ea92730839439c834518828c2),(313,p 0xd9ac59b35492e992730839439c834518828c2)] ?_
  decide +kernel

theorem step16305 : Forces 14 118 10 [1,3,0,0,8,7,9,0,5,0,6,0,2] [] Required := by
  refine priced 9999 [(238,p 0xd9ac59b35492e520e250612828f3c618830c2),(476,p 0xd9ac59b35492e520e250612828f34518828c2),(715,p 0x366b165ca524990838b1c318818c2)] ?_
  decide +kernel

theorem step16306 : Forces 14 118 10 [1,3,0,0,8,7,0,9,5,0,6,0,2] [] Required := by
  refine priced 10003 [(741,p 0xd9ac59b35491aa41524e612728f34618830c2),(370,p 0xd9ac58a52888e73091c318818c2)] ?_
  decide +kernel

theorem step16307 : Forces 14 118 10 [1,3,0,0,8,7,0,0,5,9,6,0,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step16308 : Forces 14 118 10 [1,3,0,0,8,7,0,0,5,0,6,9,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step7924 : Forces 14 118 9 [1,3,0,0,8,7,0,0,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step16302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16303⟩, step16304⟩, True.intro⟩, True.intro⟩, step16305⟩, step16306⟩, True.intro⟩, step16307⟩, True.intro⟩, step16308⟩, True.intro⟩
  decide +kernel

theorem step16309 : Forces 14 118 10 [1,3,0,0,0,7,8,0,5,0,6,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b366a925ca41c4a0c44f34518828c2),(2,p 0x1b358b36529254941c420c3cd24418820c2),(2,p 0x366b16294a26420e3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step16310 : Forces 14 118 10 [1,3,9,0,0,7,8,0,5,0,6,0,2] [] Required := by
  refine priced 10004 [(330,p 0xd9ac59b35492e520e25062678c41862083102),(165,p 0xd9ac59b2d49264a0e21061e58841842082102),(824,p 0xd9ac5972d49264a0e21061e58841842082102),(659,p 0x1b358b2e529225081a2108),(110,p 0x6cd62c52942108162108)] ?_
  decide +kernel

theorem step30082 : Forces 14 118 11 [1,3,0,9,0,7,8,0,5,0,6,0,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ac59b35492e520e250622394834518828c2),(2,p 0xd9ac59b29492a4a0e21061e314824418820c2),(2,p 0x6cd62c52944c841c314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step30083 : Forces 14 118 11 [1,3,10,9,0,7,8,0,5,0,6,0,2] [] Required := by
  refine priced 10000 [(593,p 0x6cd62cd9aa49725071283111ca40a51852882942),(85,p 0x1b358b365a925c941c4a0c3c62902946),(169,p 0xd9ac59b2d492a4a0e25061e3148),(170,p 0xd9ac59b2d49264a0e21061e3148),(593,p 0x1b358b16a51321071a2948),(85,p 0xd9ac589420294a)] ?_
  decide +kernel

theorem step30084 : Forces 14 118 11 [1,3,0,9,10,7,8,0,5,0,6,0,2] [] Required := by
  refine priced 10002 [(80,p 0x366b166cd524d9483894184a0a34618830c2),(16,p 0x366b166cd524b9483894184a0a34618830c2),(605,p 0x366b166cd524b948389418420a34518828c2),(127,p 0x1b358b36629254941c4a0c2c418820c2),(159,p 0x1b358b325a924c941c4a0c24418820c2),(32,p 0xd9ac5952949264a0e24418820c2),(255,p 0x366b16294a26420e1c318818c2),(1401,p 0x6318)] ?_
  decide +kernel

theorem step30085 : Forces 14 118 11 [1,3,0,9,0,7,8,10,5,0,6,0,2] [] Required := by
  refine collision 5 7 7 9 15 ?_
  decide +kernel

theorem step30086 : Forces 14 118 11 [1,3,0,9,0,7,8,0,5,10,6,0,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step55445 : Forces 14 118 12 [1,3,0,9,0,7,8,0,5,0,6,10,2] [11] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step55446 : Forces 14 118 12 [1,3,11,9,0,7,8,0,5,0,6,10,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step55447 : Forces 14 118 12 [1,3,0,9,11,7,8,0,5,0,6,10,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step55448 : Forces 14 118 12 [1,3,0,9,0,7,8,11,5,0,6,10,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step55449 : Forces 14 118 12 [1,3,0,9,0,7,8,0,5,11,6,10,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step30087 : Forces 14 118 11 [1,3,0,9,0,7,8,0,5,0,6,10,2] [] Required := by
  refine splitGap ?_ step55445 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55446⟩, True.intro⟩, step55447⟩, True.intro⟩, True.intro⟩, step55448⟩, True.intro⟩, step55449⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16311 : Forces 14 118 10 [1,3,0,9,0,7,8,0,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step30082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30083⟩, True.intro⟩, step30084⟩, True.intro⟩, True.intro⟩, step30085⟩, True.intro⟩, step30086⟩, True.intro⟩, step30087⟩, True.intro⟩
  decide +kernel

theorem step16312 : Forces 14 118 10 [1,3,0,0,9,7,8,0,5,0,6,0,2] [] Required := by
  refine priced 9999 [(238,p 0xd9ac59b35492e520e250612828f3c618830c2),(476,p 0xd9ac59b35492e520e250612828f34518828c2),(715,p 0x366b165ca524990838b1c318818c2)] ?_
  decide +kernel

theorem step16313 : Forces 14 118 10 [1,3,0,0,0,7,8,9,5,0,6,0,2] [] Required := by
  refine priced 10003 [(308,p 0xd9ac59b35491aa40b51c5a8c4d33c618830c2),(769,p 0x366b166ca52452903cd24418820c2),(461,p 0x6cd62c52943491c318818c2)] ?_
  decide +kernel

theorem step16314 : Forces 14 118 10 [1,3,0,0,0,7,8,0,5,9,6,0,2] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step16315 : Forces 14 118 10 [1,3,0,0,0,7,8,0,5,0,6,9,2] [] Required := by
  refine collision 5 7 10 12 15 ?_
  decide +kernel

theorem step7925 : Forces 14 118 9 [1,3,0,0,0,7,8,0,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step16309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16310⟩, step16311⟩, step16312⟩, True.intro⟩, True.intro⟩, step16313⟩, True.intro⟩, step16314⟩, True.intro⟩, step16315⟩, True.intro⟩
  decide +kernel

theorem step16316 : Forces 14 118 10 [1,3,0,0,0,7,0,8,5,0,6,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b366a922d482a49cc44f34518828c2),(2,p 0x1b358b36529229482641cc3cd24418820c2),(2,p 0x366b16294a2239cc3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step16317 : Forces 14 118 10 [1,3,9,0,0,7,0,8,5,0,6,0,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step16318 : Forces 14 118 10 [1,3,0,9,0,7,0,8,5,0,6,0,2] [] Required := by
  refine priced 42 [(1,p 0xd9ac59b35491aa41728e626414834618830c2),(1,p 0xd9ac59b35491aa41724e626414834618830c2),(1,p 0xd9ac5972d4914a41320e61a314824418820c2),(2,p 0x6cd62cb96a49320e61a314824418820c2)] ?_
  decide +kernel

theorem step16319 : Forces 14 118 10 [1,3,0,0,9,7,0,8,5,0,6,0,2] [] Required := by
  refine priced 10003 [(741,p 0xd9ac59b35491aa41524e612728f34618830c2),(370,p 0xd9ac58a52888e73091c318818c2)] ?_
  decide +kernel

theorem step16320 : Forces 14 118 10 [1,3,0,0,0,7,9,8,5,0,6,0,2] [] Required := by
  refine priced 10003 [(308,p 0xd9ac59b35491aa40b51c5a8c4d33c618830c2),(769,p 0x366b166ca52452903cd24418820c2),(461,p 0x6cd62c52943491c318818c2)] ?_
  decide +kernel

theorem step16321 : Forces 14 118 10 [1,3,0,0,0,7,0,8,5,9,6,0,2] [] Required := by
  refine priced 58 [(4,p 0x6cd62c6b1435892a49cc44f34518828c2),(2,p 0x366b16358a2641cc3cd24418820c2),(2,p 0x1b358b2239cc3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step30088 : Forces 14 118 11 [1,3,0,0,0,7,0,8,5,0,6,9,2] [10] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step30089 : Forces 14 118 11 [1,3,10,0,0,7,0,8,5,0,6,9,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step95596 : Forces 14 118 13 [1,3,0,10,0,7,0,8,5,0,6,9,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step95597 : Forces 14 118 13 [1,3,12,10,0,7,0,8,5,0,6,9,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step95598 : Forces 14 118 13 [1,3,0,10,12,7,0,8,5,0,6,9,2] [] Required := by
  refine priced 9997 [(417,p 0xd9aa48d520a92730939441c834618830c2),(416,p 0xd9aa48b520a92730939439c834618830c2)] ?_
  decide +kernel

theorem step95599 : Forces 14 118 13 [1,3,0,10,0,7,12,8,5,0,6,9,2] [] Required := by
  refine priced 9996 [(333,p 0xd9aa48d5205a8e294626414834618830c2),(1000,p 0x2e5a9229481e314824418820c2)] ?_
  decide +kernel

theorem step95600 : Forces 14 118 13 [1,3,0,10,0,7,0,8,5,12,6,9,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step55450 : Forces 14 118 12 [1,3,0,10,0,7,0,8,5,0,6,9,2] [] Required := by
  refine splitGap ?_ step95596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95597⟩, True.intro⟩, step95598⟩, True.intro⟩, step95599⟩, True.intro⟩, True.intro⟩, step95600⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30090 : Forces 14 118 11 [1,3,0,10,0,7,0,8,5,0,6,9,2] [] Required := by
  refine advance 11 13 ?_ step55450
  decide +kernel

theorem step30091 : Forces 14 118 11 [1,3,0,0,10,7,0,8,5,0,6,9,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step30092 : Forces 14 118 11 [1,3,0,0,0,7,10,8,5,0,6,9,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step30093 : Forces 14 118 11 [1,3,0,0,0,7,0,8,5,10,6,9,2] [] Required := by
  refine collision 8 10 10 12 15 ?_
  decide +kernel

theorem step16322 : Forces 14 118 10 [1,3,0,0,0,7,0,8,5,0,6,9,2] [] Required := by
  refine splitGap ?_ step30088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30089⟩, step30090⟩, step30091⟩, True.intro⟩, step30092⟩, True.intro⟩, True.intro⟩, step30093⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7926 : Forces 14 118 9 [1,3,0,0,0,7,0,8,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step16316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16317⟩, step16318⟩, step16319⟩, True.intro⟩, step16320⟩, True.intro⟩, True.intro⟩, step16321⟩, True.intro⟩, step16322⟩, True.intro⟩
  decide +kernel

theorem step7927 : Forces 14 118 9 [1,3,0,0,0,7,0,0,5,8,6,0,2] [] Required := by
  refine priced 58 [(4,p 0x1b358b1ac50d624baa49cc44f34518828c2),(2,p 0xd9ac58d628aa641cc3cd24418820c2),(2,p 0x6cd62c9a239cc3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step16323 : Forces 14 118 10 [1,3,0,0,0,7,0,0,5,0,6,8,2] [9] Required := by
  refine priced 58 [(4,p 0x6cd524baa49cc44f34518828c2),(2,p 0x6ca524aa641cc3cd24418820c2),(2,p 0xa5289a239cc3491c318818c2)] ?_
  decide +kernel

theorem step16324 : Forces 14 118 10 [1,3,9,0,0,7,0,0,5,0,6,8,2] [] Required := by
  refine priced 9998 [(175,p 0x366a925d324e62268c41862083102),(527,p 0x2e52924d11ce61a48841842082102),(1228,p 0xb94a4933c73986922106),(351,p 0x14a5133c73986922106),(1052,p 0x52944cf1ce61a2108),(176,p 0x529444f1ce6162108),(1403,p 0x14a5111ce7162108)] ?_
  decide +kernel

theorem step55451 : Forces 14 118 12 [1,3,0,9,0,7,0,0,5,0,6,8,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step55452 : Forces 14 118 12 [1,3,11,9,0,7,0,0,5,0,6,8,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step95601 : Forces 14 118 13 [1,3,0,9,11,7,0,0,5,0,6,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492ea92730839439c834518828c2),(2,p 0xd94a4954c839839ca24418820c2),(2,p 0xa5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step95602 : Forces 14 118 13 [1,3,12,9,11,7,0,0,5,0,6,8,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step137697 : Forces 14 118 14 [1,3,0,9,11,7,12,0,5,0,6,8,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step137698 : Forces 14 118 14 [1,3,13,9,11,7,12,0,5,0,6,8,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step137699 : Forces 14 118 14 [1,3,0,9,11,7,12,13,5,0,6,8,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step137700 : Forces 14 118 14 [1,3,0,9,11,7,12,0,5,13,6,8,2] [] Required := by
  refine collision 3 6 9 12 27 ?_
  decide +kernel

theorem step95603 : Forces 14 118 13 [1,3,0,9,11,7,12,0,5,0,6,8,2] [] Required := by
  refine splitGap ?_ step137697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137698⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137699⟩, True.intro⟩, step137700⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95604 : Forces 14 118 13 [1,3,0,9,11,7,0,12,5,0,6,8,2] [] Required := by
  refine priced 9997 [(417,p 0xd9aa48d520a92730939441c834618830c2),(416,p 0xd9aa48b520a92730939439c834618830c2)] ?_
  decide +kernel

theorem step95605 : Forces 14 118 13 [1,3,0,9,11,7,0,0,5,12,6,8,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step55453 : Forces 14 118 12 [1,3,0,9,11,7,0,0,5,0,6,8,2] [] Required := by
  refine splitGap ?_ step95601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95602⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95603⟩, step95604⟩, True.intro⟩, step95605⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95606 : Forces 14 118 13 [1,3,0,9,0,7,11,0,5,0,6,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step95607 : Forces 14 118 13 [1,3,12,9,0,7,11,0,5,0,6,8,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step137701 : Forces 14 118 14 [1,3,0,9,12,7,11,0,5,0,6,8,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step137702 : Forces 14 118 14 [1,3,13,9,12,7,11,0,5,0,6,8,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step137703 : Forces 14 118 14 [1,3,0,9,12,7,11,13,5,0,6,8,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step137704 : Forces 14 118 14 [1,3,0,9,12,7,11,0,5,13,6,8,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step95608 : Forces 14 118 13 [1,3,0,9,12,7,11,0,5,0,6,8,2] [] Required := by
  refine splitGap ?_ step137701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137702⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137703⟩, True.intro⟩, step137704⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137705 : Forces 14 118 14 [1,3,0,9,0,7,11,12,5,0,6,8,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step137706 : Forces 14 118 14 [1,3,13,9,0,7,11,12,5,0,6,8,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step174854 : Forces 14 118 16 [1,3,0,9,13,7,11,12,5,0,6,8,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step174855 : Forces 14 118 16 [1,3,15,9,13,7,11,12,5,0,6,8,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step174856 : Forces 14 118 16 [1,3,0,9,13,7,11,12,5,15,6,8,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step163685 : Forces 14 118 15 [1,3,0,9,13,7,11,12,5,0,6,8,2] [] Required := by
  refine splitGap ?_ step174854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174855⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174856⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137707 : Forces 14 118 14 [1,3,0,9,13,7,11,12,5,0,6,8,2] [] Required := by
  refine advance 10 12 ?_ step163685
  decide +kernel

theorem step137708 : Forces 14 118 14 [1,3,0,9,0,7,11,12,5,13,6,8,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step95609 : Forces 14 118 13 [1,3,0,9,0,7,11,12,5,0,6,8,2] [] Required := by
  refine splitGap ?_ step137705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137706⟩, True.intro⟩, step137707⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137708⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95610 : Forces 14 118 13 [1,3,0,9,0,7,11,0,5,12,6,8,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step55454 : Forces 14 118 12 [1,3,0,9,0,7,11,0,5,0,6,8,2] [] Required := by
  refine splitGap ?_ step95606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95607⟩, True.intro⟩, step95608⟩, True.intro⟩, True.intro⟩, step95609⟩, True.intro⟩, step95610⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55455 : Forces 14 118 12 [1,3,0,9,0,7,0,11,5,0,6,8,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step55456 : Forces 14 118 12 [1,3,0,9,0,7,0,0,5,11,6,8,2] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step30094 : Forces 14 118 11 [1,3,0,9,0,7,0,0,5,0,6,8,2] [] Required := by
  refine splitGap ?_ step55451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55452⟩, True.intro⟩, step55453⟩, True.intro⟩, step55454⟩, step55455⟩, True.intro⟩, step55456⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16325 : Forces 14 118 10 [1,3,0,9,0,7,0,0,5,0,6,8,2] [] Required := by
  refine advance 11 13 ?_ step30094
  decide +kernel

theorem step16326 : Forces 14 118 10 [1,3,0,0,9,7,0,0,5,0,6,8,2] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step16327 : Forces 14 118 10 [1,3,0,0,0,7,9,0,5,0,6,8,2] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step16328 : Forces 14 118 10 [1,3,0,0,0,7,0,9,5,0,6,8,2] [] Required := by
  refine collision 7 9 10 12 14 ?_
  decide +kernel

theorem step16329 : Forces 14 118 10 [1,3,0,0,0,7,0,0,5,9,6,8,2] [] Required := by
  refine collision 8 10 10 12 14 ?_
  decide +kernel

theorem step7928 : Forces 14 118 9 [1,3,0,0,0,7,0,0,5,0,6,8,2] [] Required := by
  refine splitGap ?_ step16323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16324⟩, step16325⟩, step16326⟩, True.intro⟩, step16327⟩, step16328⟩, True.intro⟩, step16329⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3340 : Forces 14 118 8 [1,3,0,0,0,7,0,0,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step7921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7922⟩, step7923⟩, step7924⟩, True.intro⟩, step7925⟩, step7926⟩, True.intro⟩, step7927⟩, True.intro⟩, step7928⟩, True.intro⟩
  decide +kernel

end Pure14L118
