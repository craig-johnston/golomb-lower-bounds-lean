import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7905 : Forces 14 118 9 [1,3,0,7,0,0,0,0,5,0,6,0,2] [8] Required := by
  refine priced 58 [(4,p 0x366b166cd524baa9a2394834518828c2),(2,p 0x366b166ca524aa689e314824418820c2),(2,p 0x366b16294a2689e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step7906 : Forces 14 118 9 [1,3,8,7,0,0,0,0,5,0,6,0,2] [] Required := by
  refine priced 10002 [(517,p 0x1b358b366a925d54d11ca40c51852882942),(62,p 0x1b358b365a925534511ca40a51852882942),(27,p 0x1b358b365a9255344f18a40a51852882942),(418,p 0x366b166cb524aa689e3148),(27,p 0x366b166cb5249a679e3148),(10,p 0xd9ac58c5289a279a3148),(99,p 0xd9ac58b5289a279a2948),(275,p 0x366b16294a2689e314a),(89,p 0x366b16294a2689a314a),(10,p 0x366b16294a2289a294a),(179,p 0x1b358b2279a294a)] ?_
  decide +kernel

theorem step7907 : Forces 14 118 9 [1,3,0,7,8,0,0,0,5,0,6,0,2] [] Required := by
  refine priced 10001 [(851,p 0x1b358b366a925d54c8314398834518828c2),(213,p 0x1b358b2e52924d344731431882c418820c2),(213,p 0x6cc62c99e318c)] ?_
  decide +kernel

theorem step16246 : Forces 14 118 10 [1,3,0,7,0,8,0,0,5,0,6,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b366a925d524e622394834518828c2),(2,p 0x1b358b36529255320e61e314824418820c2),(2,p 0x1b358b14a513447398314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step16247 : Forces 14 118 10 [1,3,9,7,0,8,0,0,5,0,6,0,2] [] Required := by
  refine priced 10002 [(517,p 0xd9ac59b35492ea9273111ca40c51852882942),(62,p 0xd9ac59b2d492a99073111ca40a51852882942),(27,p 0xd9ac59b2d492a990730f18a40a51852882942),(418,p 0x1b358b365a9255320e61e3148),(27,p 0x1b358b365a924d31ce61e3148),(10,p 0x6cd62c62944d11ce61a3148),(99,p 0x6cd62c5a944d11ce61a2948),(275,p 0x1b358b14a513447398314a),(89,p 0x6cd62c52944c839c314a),(10,p 0x6cd62c529444839c294a),(179,p 0x366b1644739c294a)] ?_
  decide +kernel

theorem step16248 : Forces 14 118 10 [1,3,0,7,9,8,0,0,5,0,6,0,2] [] Required := by
  refine priced 10006 [(313,p 0xd9ac59b35492ea92730839439c834618830c2),(312,p 0xd9ac59b35492ea92730839439c834518828c2),(313,p 0xd9ac59b35492e992730839439c834518828c2)] ?_
  decide +kernel

theorem step30031 : Forces 14 118 11 [1,3,0,7,0,8,9,0,5,0,6,0,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ac59b35492e520e250622394834518828c2),(2,p 0xd9ac59b29492a4a0e21061e314824418820c2),(2,p 0x6cd62c52944c841c314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step30032 : Forces 14 118 11 [1,3,10,7,0,8,9,0,5,0,6,0,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step30033 : Forces 14 118 11 [1,3,0,7,10,8,9,0,5,0,6,0,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step30034 : Forces 14 118 11 [1,3,0,7,0,8,9,10,5,0,6,0,2] [] Required := by
  refine priced 9996 [(333,p 0x6cd62cd9aa48d5205a8e294626414834618830c2),(667,p 0x1b358b325a9229481e314824418820c2),(333,p 0xd9ac59729491e314824418820c2)] ?_
  decide +kernel

theorem step30035 : Forces 14 118 11 [1,3,0,7,0,8,9,0,5,10,6,0,2] [] Required := by
  refine priced 58 [(4,p 0x6cd62c6b1435892e520e250622394834518828c2),(2,p 0x366b16358a2a4a0e21061e314824418820c2),(2,p 0x366b164c841c314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step55417 : Forces 14 118 12 [1,3,0,7,0,8,9,0,5,0,6,10,2] [11] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step55418 : Forces 14 118 12 [1,3,11,7,0,8,9,0,5,0,6,10,2] [] Required := by
  refine collision 2 4 10 13 18 ?_
  decide +kernel

theorem step55419 : Forces 14 118 12 [1,3,0,7,11,8,9,0,5,0,6,10,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step55420 : Forces 14 118 12 [1,3,0,7,0,8,9,11,5,0,6,10,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step55421 : Forces 14 118 12 [1,3,0,7,0,8,9,0,5,11,6,10,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step30036 : Forces 14 118 11 [1,3,0,7,0,8,9,0,5,0,6,10,2] [] Required := by
  refine splitGap ?_ step55417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55418⟩, True.intro⟩, step55419⟩, True.intro⟩, True.intro⟩, step55420⟩, True.intro⟩, step55421⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16249 : Forces 14 118 10 [1,3,0,7,0,8,9,0,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step30031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30032⟩, True.intro⟩, step30033⟩, True.intro⟩, True.intro⟩, step30034⟩, True.intro⟩, step30035⟩, True.intro⟩, step30036⟩, True.intro⟩
  decide +kernel

theorem step16250 : Forces 14 118 10 [1,3,0,7,0,8,0,9,5,0,6,0,2] [] Required := by
  refine priced 42 [(1,p 0xd9ac59b35491aa41728e626414834618830c2),(1,p 0xd9ac59b35491aa41724e626414834618830c2),(1,p 0xd9ac5972d4914a41320e61a314824418820c2),(2,p 0x6cd62cb96a49320e61a314824418820c2)] ?_
  decide +kernel

theorem step16251 : Forces 14 118 10 [1,3,0,7,0,8,0,0,5,9,6,0,2] [] Required := by
  refine priced 58 [(4,p 0xd9ac58d6286b125d524e622394834518828c2),(2,p 0x6cd62c6b1455320e61e314824418820c2),(2,p 0xd9ac593447398314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step30037 : Forces 14 118 11 [1,3,0,7,0,8,0,0,5,0,6,9,2] [10] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step30038 : Forces 14 118 11 [1,3,10,7,0,8,0,0,5,0,6,9,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step30039 : Forces 14 118 11 [1,3,0,7,10,8,0,0,5,0,6,9,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step95546 : Forces 14 118 13 [1,3,0,7,0,8,10,0,5,0,6,9,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step95547 : Forces 14 118 13 [1,3,12,7,0,8,10,0,5,0,6,9,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step95548 : Forces 14 118 13 [1,3,0,7,12,8,10,0,5,0,6,9,2] [] Required := by
  refine priced 10000 [(455,p 0x6cd524b9483894184a0a34618830c2),(454,p 0x6cd524b9483894184a0a34518828c2)] ?_
  decide +kernel

theorem step95549 : Forces 14 118 13 [1,3,0,7,0,8,10,12,5,0,6,9,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step95550 : Forces 14 118 13 [1,3,0,7,0,8,10,0,5,12,6,9,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step55422 : Forces 14 118 12 [1,3,0,7,0,8,10,0,5,0,6,9,2] [] Required := by
  refine splitGap ?_ step95546 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95547⟩, True.intro⟩, step95548⟩, True.intro⟩, True.intro⟩, step95549⟩, True.intro⟩, step95550⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30040 : Forces 14 118 11 [1,3,0,7,0,8,10,0,5,0,6,9,2] [] Required := by
  refine advance 11 13 ?_ step55422
  decide +kernel

theorem step30041 : Forces 14 118 11 [1,3,0,7,0,8,0,10,5,0,6,9,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step30042 : Forces 14 118 11 [1,3,0,7,0,8,0,0,5,10,6,9,2] [] Required := by
  refine collision 8 10 10 12 15 ?_
  decide +kernel

theorem step16252 : Forces 14 118 10 [1,3,0,7,0,8,0,0,5,0,6,9,2] [] Required := by
  refine splitGap ?_ step30037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30038⟩, True.intro⟩, step30039⟩, True.intro⟩, step30040⟩, step30041⟩, True.intro⟩, step30042⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7908 : Forces 14 118 9 [1,3,0,7,0,8,0,0,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step16246 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16247⟩, True.intro⟩, step16248⟩, True.intro⟩, step16249⟩, step16250⟩, True.intro⟩, step16251⟩, True.intro⟩, step16252⟩, True.intro⟩
  decide +kernel

theorem step16253 : Forces 14 118 10 [1,3,0,7,0,0,8,0,5,0,6,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b366a925ca41c9a2394834518828c2),(2,p 0x1b358b36529254941c89e314824418820c2),(2,p 0x1b358b14a51321071e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step16254 : Forces 14 118 10 [1,3,9,7,0,0,8,0,5,0,6,0,2] [] Required := by
  refine priced 10002 [(517,p 0xd9ac59b35492e520e4d11ca40c51852882942),(62,p 0xd9ac59b2d492a4a0e4511ca40a51852882942),(27,p 0xd9ac59b2d492a4a0e44f18a40a51852882942),(418,p 0x1b358b365a9254941c89e3148),(27,p 0x1b358b365a924c941c79e3148),(10,p 0x6cd62c62944c841c79a3148),(99,p 0x6cd62c5a944c841c79a2948),(275,p 0x1b358b14a51321071e314a),(89,p 0x1b358b14a51321071a314a),(10,p 0x1b358b14a51121071a294a),(179,p 0x366b1621081a294a)] ?_
  decide +kernel

theorem step16255 : Forces 14 118 10 [1,3,0,7,9,0,8,0,5,0,6,0,2] [] Required := by
  refine priced 10000 [(847,p 0xd9ac59b35492e520e4c8314398834518828c2),(170,p 0xd9ac5972d49264a0e4c831439882c518828c2),(339,p 0xc6304210)] ?_
  decide +kernel

theorem step16256 : Forces 14 118 10 [1,3,0,7,0,9,8,0,5,0,6,0,2] [] Required := by
  refine priced 10001 [(667,p 0xd9ac59b35492e520e25062239482c518828c2),(666,p 0xd9ac5972d49264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step16257 : Forces 14 118 10 [1,3,0,7,0,0,8,9,5,0,6,0,2] [] Required := by
  refine priced 10002 [(667,p 0xd9ac59b354916a40b51c9a641482c518828c2),(666,p 0x366b165ca52489a294824418820c2)] ?_
  decide +kernel

theorem step16258 : Forces 14 118 10 [1,3,0,7,0,0,8,0,5,9,6,0,2] [] Required := by
  refine priced 58 [(4,p 0xd9ac58d6286b125ca41c9a2394834518828c2),(2,p 0x6cd62c6b1454941c89e314824418820c2),(2,p 0xd9ac59321071e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step30043 : Forces 14 118 11 [1,3,0,7,0,0,8,0,5,0,6,9,2] [10] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step30044 : Forces 14 118 11 [1,3,10,7,0,0,8,0,5,0,6,9,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step30045 : Forces 14 118 11 [1,3,0,7,10,0,8,0,5,0,6,9,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step95551 : Forces 14 118 13 [1,3,0,7,0,10,8,0,5,0,6,9,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step95552 : Forces 14 118 13 [1,3,12,7,0,10,8,0,5,0,6,9,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step137663 : Forces 14 118 14 [1,3,0,7,12,10,8,0,5,0,6,9,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step137664 : Forces 14 118 14 [1,3,13,7,12,10,8,0,5,0,6,9,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step137665 : Forces 14 118 14 [1,3,0,7,12,10,8,13,5,0,6,9,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step137666 : Forces 14 118 14 [1,3,0,7,12,10,8,0,5,13,6,9,2] [] Required := by
  refine collision 4 7 9 13 30 ?_
  decide +kernel

theorem step95553 : Forces 14 118 13 [1,3,0,7,12,10,8,0,5,0,6,9,2] [] Required := by
  refine splitGap ?_ step137663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137664⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137665⟩, True.intro⟩, step137666⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95554 : Forces 14 118 13 [1,3,0,7,0,10,8,12,5,0,6,9,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step95555 : Forces 14 118 13 [1,3,0,7,0,10,8,0,5,12,6,9,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step55423 : Forces 14 118 12 [1,3,0,7,0,10,8,0,5,0,6,9,2] [] Required := by
  refine splitGap ?_ step95551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95552⟩, True.intro⟩, step95553⟩, True.intro⟩, True.intro⟩, step95554⟩, True.intro⟩, step95555⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30046 : Forces 14 118 11 [1,3,0,7,0,10,8,0,5,0,6,9,2] [] Required := by
  refine advance 11 13 ?_ step55423
  decide +kernel

theorem step30047 : Forces 14 118 11 [1,3,0,7,0,0,8,10,5,0,6,9,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step30048 : Forces 14 118 11 [1,3,0,7,0,0,8,0,5,10,6,9,2] [] Required := by
  refine collision 8 10 10 12 15 ?_
  decide +kernel

theorem step16259 : Forces 14 118 10 [1,3,0,7,0,0,8,0,5,0,6,9,2] [] Required := by
  refine splitGap ?_ step30043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30044⟩, True.intro⟩, step30045⟩, step30046⟩, True.intro⟩, step30047⟩, True.intro⟩, step30048⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7909 : Forces 14 118 9 [1,3,0,7,0,0,8,0,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step16253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16254⟩, True.intro⟩, step16255⟩, step16256⟩, True.intro⟩, step16257⟩, True.intro⟩, step16258⟩, True.intro⟩, step16259⟩, True.intro⟩
  decide +kernel

theorem step16260 : Forces 14 118 10 [1,3,0,7,0,0,0,8,5,0,6,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b366a922d482a9a2394834518828c2),(2,p 0x1b358b36529229482689e314824418820c2),(2,p 0xd9ac58a52889e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step16261 : Forces 14 118 10 [1,3,9,7,0,0,0,8,5,0,6,0,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step16262 : Forces 14 118 10 [1,3,0,7,9,0,0,8,5,0,6,0,2] [] Required := by
  refine priced 10003 [(526,p 0xd9ac59b354916a4154c8314398834518828c2),(527,p 0xd9ac59b2d4916a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step16263 : Forces 14 118 10 [1,3,0,7,0,9,0,8,5,0,6,0,2] [] Required := by
  refine priced 42 [(1,p 0xd9ac59b35491aa41728e626414834618830c2),(1,p 0xd9ac59b35491aa41724e626414834618830c2),(1,p 0xd9ac5972d4914a41320e61a314824418820c2),(2,p 0x6cd62cb96a49320e61a314824418820c2)] ?_
  decide +kernel

theorem step16264 : Forces 14 118 10 [1,3,0,7,0,0,9,8,5,0,6,0,2] [] Required := by
  refine priced 10002 [(667,p 0xd9ac59b354916a40b51c9a641482c518828c2),(666,p 0x366b165ca52489a294824418820c2)] ?_
  decide +kernel

theorem step16265 : Forces 14 118 10 [1,3,0,7,0,0,0,8,5,9,6,0,2] [] Required := by
  refine priced 58 [(4,p 0x6cd62c6b1435892a9a2394834518828c2),(2,p 0x366b16358a2689e314824418820c2),(2,p 0x6cd62c89e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step30049 : Forces 14 118 11 [1,3,0,7,0,0,0,8,5,0,6,9,2] [10] Required := by
  refine priced 58 [(4,p 0x366a922d482a9a2394834518828c2),(2,p 0x36529229482689e314824418820c2),(2,p 0xa52889e314a1c318818c2)] ?_
  decide +kernel

theorem step30050 : Forces 14 118 11 [1,3,10,7,0,0,0,8,5,0,6,9,2] [] Required := by
  refine collision 2 4 10 13 17 ?_
  decide +kernel

theorem step30051 : Forces 14 118 11 [1,3,0,7,10,0,0,8,5,0,6,9,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step95556 : Forces 14 118 13 [1,3,0,7,0,10,0,8,5,0,6,9,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step95557 : Forces 14 118 13 [1,3,12,7,0,10,0,8,5,0,6,9,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step95558 : Forces 14 118 13 [1,3,0,7,12,10,0,8,5,0,6,9,2] [] Required := by
  refine priced 9997 [(417,p 0xd9aa48d520a92730939441c834618830c2),(416,p 0xd9aa48b520a92730939439c834618830c2)] ?_
  decide +kernel

theorem step163673 : Forces 14 118 15 [1,3,0,7,0,10,12,8,5,0,6,9,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step163674 : Forces 14 118 15 [1,3,14,7,0,10,12,8,5,0,6,9,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step181474 : Forces 14 118 17 [1,3,0,7,14,10,12,8,5,0,6,9,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181475 : Forces 14 118 17 [1,3,16,7,14,10,12,8,5,0,6,9,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step181476 : Forces 14 118 17 [1,3,0,7,14,10,12,8,5,16,6,9,2] [] Required := by
  refine collision 3 6 9 12 31 ?_
  decide +kernel

theorem step174840 : Forces 14 118 16 [1,3,0,7,14,10,12,8,5,0,6,9,2] [] Required := by
  refine splitGap ?_ step181474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181475⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181476⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163675 : Forces 14 118 15 [1,3,0,7,14,10,12,8,5,0,6,9,2] [] Required := by
  refine advance 10 12 ?_ step174840
  decide +kernel

theorem step163676 : Forces 14 118 15 [1,3,0,7,0,10,12,8,5,14,6,9,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step137667 : Forces 14 118 14 [1,3,0,7,0,10,12,8,5,0,6,9,2] [] Required := by
  refine splitGap ?_ step163673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163674⟩, True.intro⟩, step163675⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163676⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95559 : Forces 14 118 13 [1,3,0,7,0,10,12,8,5,0,6,9,2] [] Required := by
  refine advance 7 9 ?_ step137667
  decide +kernel

theorem step95560 : Forces 14 118 13 [1,3,0,7,0,10,0,8,5,12,6,9,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step55424 : Forces 14 118 12 [1,3,0,7,0,10,0,8,5,0,6,9,2] [] Required := by
  refine splitGap ?_ step95556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95557⟩, True.intro⟩, step95558⟩, True.intro⟩, step95559⟩, True.intro⟩, True.intro⟩, step95560⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30052 : Forces 14 118 11 [1,3,0,7,0,10,0,8,5,0,6,9,2] [] Required := by
  refine advance 11 13 ?_ step55424
  decide +kernel

theorem step95561 : Forces 14 118 13 [1,3,0,7,0,0,10,8,5,0,6,9,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step95562 : Forces 14 118 13 [1,3,12,7,0,0,10,8,5,0,6,9,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step95563 : Forces 14 118 13 [1,3,0,7,12,0,10,8,5,0,6,9,2] [] Required := by
  refine priced 9999 [(769,p 0xd9aa48b520528e4c831439882c518828c2),(513,p 0x1729491e318a24418820c2),(1539,p 0x318c)] ?_
  decide +kernel

theorem step163677 : Forces 14 118 15 [1,3,0,7,0,12,10,8,5,0,6,9,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step163678 : Forces 14 118 15 [1,3,14,7,0,12,10,8,5,0,6,9,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step181477 : Forces 14 118 17 [1,3,0,7,14,12,10,8,5,0,6,9,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181478 : Forces 14 118 17 [1,3,16,7,14,12,10,8,5,0,6,9,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step181479 : Forces 14 118 17 [1,3,0,7,14,12,10,8,5,16,6,9,2] [] Required := by
  refine collision 3 6 9 13 33 ?_
  decide +kernel

theorem step174841 : Forces 14 118 16 [1,3,0,7,14,12,10,8,5,0,6,9,2] [] Required := by
  refine splitGap ?_ step181477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181478⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181479⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163679 : Forces 14 118 15 [1,3,0,7,14,12,10,8,5,0,6,9,2] [] Required := by
  refine advance 10 12 ?_ step174841
  decide +kernel

theorem step163680 : Forces 14 118 15 [1,3,0,7,0,12,10,8,5,14,6,9,2] [] Required := by
  refine priced 58 [(4,p 0x22394834518828c2),(2,p 0x1e314824418820c2),(2,p 0x314a1c318818c2)] ?_
  decide +kernel

theorem step137668 : Forces 14 118 14 [1,3,0,7,0,12,10,8,5,0,6,9,2] [] Required := by
  refine splitGap ?_ step163677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163678⟩, True.intro⟩, step163679⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163680⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95564 : Forces 14 118 13 [1,3,0,7,0,12,10,8,5,0,6,9,2] [] Required := by
  refine advance 7 9 ?_ step137668
  decide +kernel

theorem step95565 : Forces 14 118 13 [1,3,0,7,0,0,10,8,5,12,6,9,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step55425 : Forces 14 118 12 [1,3,0,7,0,0,10,8,5,0,6,9,2] [] Required := by
  refine splitGap ?_ step95561 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95562⟩, True.intro⟩, step95563⟩, step95564⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95565⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30053 : Forces 14 118 11 [1,3,0,7,0,0,10,8,5,0,6,9,2] [] Required := by
  refine advance 11 13 ?_ step55425
  decide +kernel

theorem step30054 : Forces 14 118 11 [1,3,0,7,0,0,0,8,5,10,6,9,2] [] Required := by
  refine collision 8 10 10 12 15 ?_
  decide +kernel

theorem step16266 : Forces 14 118 10 [1,3,0,7,0,0,0,8,5,0,6,9,2] [] Required := by
  refine splitGap ?_ step30049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30050⟩, True.intro⟩, step30051⟩, step30052⟩, step30053⟩, True.intro⟩, True.intro⟩, step30054⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7910 : Forces 14 118 9 [1,3,0,7,0,0,0,8,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step16260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16261⟩, True.intro⟩, step16262⟩, step16263⟩, step16264⟩, True.intro⟩, True.intro⟩, step16265⟩, True.intro⟩, step16266⟩, True.intro⟩
  decide +kernel

theorem step7911 : Forces 14 118 9 [1,3,0,7,0,0,0,0,5,8,6,0,2] [] Required := by
  refine priced 58 [(4,p 0x1b358b1ac50d624baa9a2394834518828c2),(2,p 0xd9ac58d628aa689e314824418820c2),(2,p 0x1b358b2689e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step16267 : Forces 14 118 10 [1,3,0,7,0,0,0,0,5,0,6,8,2] [9] Required := by
  refine priced 58 [(4,p 0x6cd524baa9a2394834518828c2),(2,p 0x6ca524aa689e314824418820c2),(2,p 0x294a2689e314a1c318818c2)] ?_
  decide +kernel

theorem step16268 : Forces 14 118 10 [1,3,9,7,0,0,0,0,5,0,6,8,2] [] Required := by
  refine collision 2 4 10 13 16 ?_
  decide +kernel

theorem step16269 : Forces 14 118 10 [1,3,0,7,9,0,0,0,5,0,6,8,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step55426 : Forces 14 118 12 [1,3,0,7,0,9,0,0,5,0,6,8,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step55427 : Forces 14 118 12 [1,3,11,7,0,9,0,0,5,0,6,8,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step55428 : Forces 14 118 12 [1,3,0,7,11,9,0,0,5,0,6,8,2] [] Required := by
  refine priced 10 [(1,p 0x1b35492e992730839439c834518828c2),(1,p 0x2239ce)] ?_
  decide +kernel

theorem step95566 : Forces 14 118 13 [1,3,0,7,0,9,11,0,5,0,6,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step95567 : Forces 14 118 13 [1,3,12,7,0,9,11,0,5,0,6,8,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step137669 : Forces 14 118 14 [1,3,0,7,12,9,11,0,5,0,6,8,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step137670 : Forces 14 118 14 [1,3,13,7,12,9,11,0,5,0,6,8,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step174842 : Forces 14 118 16 [1,3,0,7,12,9,11,13,5,0,6,8,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step174843 : Forces 14 118 16 [1,3,15,7,12,9,11,13,5,0,6,8,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step174844 : Forces 14 118 16 [1,3,0,7,12,9,11,13,5,15,6,8,2] [] Required := by
  refine collision 6 9 9 12 29 ?_
  decide +kernel

theorem step163681 : Forces 14 118 15 [1,3,0,7,12,9,11,13,5,0,6,8,2] [] Required := by
  refine splitGap ?_ step174842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174843⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174844⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137671 : Forces 14 118 14 [1,3,0,7,12,9,11,13,5,0,6,8,2] [] Required := by
  refine advance 10 12 ?_ step163681
  decide +kernel

theorem step137672 : Forces 14 118 14 [1,3,0,7,12,9,11,0,5,13,6,8,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step95568 : Forces 14 118 13 [1,3,0,7,12,9,11,0,5,0,6,8,2] [] Required := by
  refine splitGap ?_ step137669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137670⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137671⟩, True.intro⟩, step137672⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137673 : Forces 14 118 14 [1,3,0,7,0,9,11,12,5,0,6,8,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step137674 : Forces 14 118 14 [1,3,13,7,0,9,11,12,5,0,6,8,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step137675 : Forces 14 118 14 [1,3,0,7,13,9,11,12,5,0,6,8,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step137676 : Forces 14 118 14 [1,3,0,7,0,9,11,12,5,13,6,8,2] [] Required := by
  refine collision 5 8 8 12 32 ?_
  decide +kernel

theorem step95569 : Forces 14 118 13 [1,3,0,7,0,9,11,12,5,0,6,8,2] [] Required := by
  refine splitGap ?_ step137673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137674⟩, True.intro⟩, step137675⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137676⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95570 : Forces 14 118 13 [1,3,0,7,0,9,11,0,5,12,6,8,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step55429 : Forces 14 118 12 [1,3,0,7,0,9,11,0,5,0,6,8,2] [] Required := by
  refine splitGap ?_ step95566 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95567⟩, True.intro⟩, step95568⟩, True.intro⟩, True.intro⟩, step95569⟩, True.intro⟩, step95570⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55430 : Forces 14 118 12 [1,3,0,7,0,9,0,11,5,0,6,8,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step55431 : Forces 14 118 12 [1,3,0,7,0,9,0,0,5,11,6,8,2] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step30055 : Forces 14 118 11 [1,3,0,7,0,9,0,0,5,0,6,8,2] [] Required := by
  refine splitGap ?_ step55426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55427⟩, True.intro⟩, step55428⟩, True.intro⟩, step55429⟩, step55430⟩, True.intro⟩, step55431⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16270 : Forces 14 118 10 [1,3,0,7,0,9,0,0,5,0,6,8,2] [] Required := by
  refine advance 11 13 ?_ step30055
  decide +kernel

theorem step55432 : Forces 14 118 12 [1,3,0,7,0,0,9,0,5,0,6,8,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step55433 : Forces 14 118 12 [1,3,11,7,0,0,9,0,5,0,6,8,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step95571 : Forces 14 118 13 [1,3,0,7,11,0,9,0,5,0,6,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step95572 : Forces 14 118 13 [1,3,12,7,11,0,9,0,5,0,6,8,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step137677 : Forces 14 118 14 [1,3,0,7,11,12,9,0,5,0,6,8,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step137678 : Forces 14 118 14 [1,3,13,7,11,12,9,0,5,0,6,8,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step137679 : Forces 14 118 14 [1,3,0,7,11,12,9,13,5,0,6,8,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step137680 : Forces 14 118 14 [1,3,0,7,11,12,9,0,5,13,6,8,2] [] Required := by
  refine collision 4 7 8 12 32 ?_
  decide +kernel

theorem step95573 : Forces 14 118 13 [1,3,0,7,11,12,9,0,5,0,6,8,2] [] Required := by
  refine splitGap ?_ step137677 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137678⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137679⟩, True.intro⟩, step137680⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137681 : Forces 14 118 14 [1,3,0,7,11,0,9,12,5,0,6,8,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step137682 : Forces 14 118 14 [1,3,13,7,11,0,9,12,5,0,6,8,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step174845 : Forces 14 118 16 [1,3,0,7,11,13,9,12,5,0,6,8,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step174846 : Forces 14 118 16 [1,3,15,7,11,13,9,12,5,0,6,8,2] [] Required := by
  refine collision 0 4 6 9 26 ?_
  decide +kernel

theorem step174847 : Forces 14 118 16 [1,3,0,7,11,13,9,12,5,15,6,8,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step163682 : Forces 14 118 15 [1,3,0,7,11,13,9,12,5,0,6,8,2] [] Required := by
  refine splitGap ?_ step174845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174846⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174847⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137683 : Forces 14 118 14 [1,3,0,7,11,13,9,12,5,0,6,8,2] [] Required := by
  refine advance 10 12 ?_ step163682
  decide +kernel

theorem step137684 : Forces 14 118 14 [1,3,0,7,11,0,9,12,5,13,6,8,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step95574 : Forces 14 118 13 [1,3,0,7,11,0,9,12,5,0,6,8,2] [] Required := by
  refine splitGap ?_ step137681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137682⟩, True.intro⟩, True.intro⟩, step137683⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137684⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95575 : Forces 14 118 13 [1,3,0,7,11,0,9,0,5,12,6,8,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step55434 : Forces 14 118 12 [1,3,0,7,11,0,9,0,5,0,6,8,2] [] Required := by
  refine splitGap ?_ step95571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95572⟩, True.intro⟩, True.intro⟩, step95573⟩, True.intro⟩, step95574⟩, True.intro⟩, step95575⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95576 : Forces 14 118 13 [1,3,0,7,0,11,9,0,5,0,6,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step95577 : Forces 14 118 13 [1,3,12,7,0,11,9,0,5,0,6,8,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step137685 : Forces 14 118 14 [1,3,0,7,12,11,9,0,5,0,6,8,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step137686 : Forces 14 118 14 [1,3,13,7,12,11,9,0,5,0,6,8,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step174848 : Forces 14 118 16 [1,3,0,7,12,11,9,13,5,0,6,8,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step174849 : Forces 14 118 16 [1,3,15,7,12,11,9,13,5,0,6,8,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step174850 : Forces 14 118 16 [1,3,0,7,12,11,9,13,5,15,6,8,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step163683 : Forces 14 118 15 [1,3,0,7,12,11,9,13,5,0,6,8,2] [] Required := by
  refine splitGap ?_ step174848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174849⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174850⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137687 : Forces 14 118 14 [1,3,0,7,12,11,9,13,5,0,6,8,2] [] Required := by
  refine advance 10 12 ?_ step163683
  decide +kernel

theorem step137688 : Forces 14 118 14 [1,3,0,7,12,11,9,0,5,13,6,8,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step95578 : Forces 14 118 13 [1,3,0,7,12,11,9,0,5,0,6,8,2] [] Required := by
  refine splitGap ?_ step137685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137686⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137687⟩, True.intro⟩, step137688⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137689 : Forces 14 118 14 [1,3,0,7,0,11,9,12,5,0,6,8,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step137690 : Forces 14 118 14 [1,3,13,7,0,11,9,12,5,0,6,8,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step137691 : Forces 14 118 14 [1,3,0,7,13,11,9,12,5,0,6,8,2] [] Required := by
  refine collision 3 5 5 7 20 ?_
  decide +kernel

theorem step137692 : Forces 14 118 14 [1,3,0,7,0,11,9,12,5,13,6,8,2] [] Required := by
  refine collision 5 8 8 12 32 ?_
  decide +kernel

theorem step95579 : Forces 14 118 13 [1,3,0,7,0,11,9,12,5,0,6,8,2] [] Required := by
  refine splitGap ?_ step137689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137690⟩, True.intro⟩, step137691⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137692⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95580 : Forces 14 118 13 [1,3,0,7,0,11,9,0,5,12,6,8,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step55435 : Forces 14 118 12 [1,3,0,7,0,11,9,0,5,0,6,8,2] [] Required := by
  refine splitGap ?_ step95576 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95577⟩, True.intro⟩, step95578⟩, True.intro⟩, True.intro⟩, step95579⟩, True.intro⟩, step95580⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55436 : Forces 14 118 12 [1,3,0,7,0,0,9,11,5,0,6,8,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step55437 : Forces 14 118 12 [1,3,0,7,0,0,9,0,5,11,6,8,2] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step30056 : Forces 14 118 11 [1,3,0,7,0,0,9,0,5,0,6,8,2] [] Required := by
  refine splitGap ?_ step55432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55433⟩, True.intro⟩, step55434⟩, step55435⟩, True.intro⟩, step55436⟩, True.intro⟩, step55437⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16271 : Forces 14 118 10 [1,3,0,7,0,0,9,0,5,0,6,8,2] [] Required := by
  refine advance 11 13 ?_ step30056
  decide +kernel

theorem step16272 : Forces 14 118 10 [1,3,0,7,0,0,0,9,5,0,6,8,2] [] Required := by
  refine collision 7 9 10 12 14 ?_
  decide +kernel

theorem step16273 : Forces 14 118 10 [1,3,0,7,0,0,0,0,5,9,6,8,2] [] Required := by
  refine collision 8 10 10 12 14 ?_
  decide +kernel

theorem step7912 : Forces 14 118 9 [1,3,0,7,0,0,0,0,5,0,6,8,2] [] Required := by
  refine splitGap ?_ step16267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16268⟩, True.intro⟩, step16269⟩, step16270⟩, step16271⟩, step16272⟩, True.intro⟩, step16273⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3338 : Forces 14 118 8 [1,3,0,7,0,0,0,0,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step7905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7906⟩, True.intro⟩, step7907⟩, step7908⟩, step7909⟩, step7910⟩, True.intro⟩, step7911⟩, True.intro⟩, step7912⟩, True.intro⟩
  decide +kernel

theorem step7913 : Forces 14 118 9 [1,3,0,0,7,0,0,0,5,0,6,0,2] [8] Required := by
  refine priced 58 [(4,p 0x366b166cd524baa990628f34518828c2),(2,p 0x366b166ca524aa688e628d24418820c2),(2,p 0xd9ac58a5289a278c62891c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step7914 : Forces 14 118 9 [1,3,8,0,7,0,0,0,5,0,6,0,2] [] Required := by
  refine priced 9998 [(192,p 0x1b358b366a925d54c931478c41862083102),(673,p 0x1b358b366a925d34c831468a41852082902),(289,p 0x1b358b2e5a924d33c731458841842082102),(673,p 0xd63089e318c),(288,p 0x358c1e318c)] ?_
  decide +kernel

theorem step7915 : Forces 14 118 9 [1,3,0,8,7,0,0,0,5,0,6,0,2] [] Required := by
  refine priced 10001 [(851,p 0x1b358b366a925d54c8314398834518828c2),(213,p 0x1b358b2e52924d344731431882c418820c2),(213,p 0x6cc62c99e318c)] ?_
  decide +kernel

theorem step16274 : Forces 14 118 10 [1,3,0,0,7,8,0,0,5,0,6,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b366a925d524e610728f34518828c2),(2,p 0x1b358b36529255320e60e728d24418820c2),(2,p 0x366b16294a2688e73091c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step16275 : Forces 14 118 10 [1,3,9,0,7,8,0,0,5,0,6,0,2] [] Required := by
  refine priced 10004 [(172,p 0xd9ac59b354936a92730939478c41862083102),(518,p 0xd9ac59b35492ea92730939478c41862083102),(517,p 0xd9ac59729492678e73073942108),(345,p 0x1b358b14a5133c73982108),(172,p 0x6cd62c52944c739c2108)] ?_
  decide +kernel

theorem step16276 : Forces 14 118 10 [1,3,0,9,7,8,0,0,5,0,6,0,2] [] Required := by
  refine priced 10006 [(313,p 0xd9ac59b35492ea92730839439c834618830c2),(312,p 0xd9ac59b35492ea92730839439c834518828c2),(313,p 0xd9ac59b35492e992730839439c834518828c2)] ?_
  decide +kernel

theorem step16277 : Forces 14 118 10 [1,3,0,0,7,8,9,0,5,0,6,0,2] [] Required := by
  refine priced 9999 [(238,p 0xd9ac59b35492e520e250612828f3c618830c2),(476,p 0xd9ac59b35492e520e250612828f34518828c2),(715,p 0x366b165ca524990838b1c318818c2)] ?_
  decide +kernel

theorem step16278 : Forces 14 118 10 [1,3,0,0,7,8,0,9,5,0,6,0,2] [] Required := by
  refine priced 10003 [(741,p 0xd9ac59b35491aa41524e612728f34618830c2),(370,p 0xd9ac58a52888e73091c318818c2)] ?_
  decide +kernel

theorem step16279 : Forces 14 118 10 [1,3,0,0,7,8,0,0,5,9,6,0,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step16280 : Forces 14 118 10 [1,3,0,0,7,8,0,0,5,0,6,9,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step7916 : Forces 14 118 9 [1,3,0,0,7,8,0,0,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step16274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16275⟩, step16276⟩, True.intro⟩, True.intro⟩, step16277⟩, step16278⟩, True.intro⟩, step16279⟩, True.intro⟩, step16280⟩, True.intro⟩
  decide +kernel

theorem step16281 : Forces 14 118 10 [1,3,0,0,7,0,8,0,5,0,6,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b366a925ca41c990628f34518828c2),(2,p 0x1b358b36529254941c88e628d24418820c2),(2,p 0x6cd62c52944c841c78c62891c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step30057 : Forces 14 118 11 [1,3,9,0,7,0,8,0,5,0,6,0,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ac59b35492e520e4c831478c41852082902),(2,p 0xd9ac59b29492a4a0e44731468841842082102),(2,p 0x366b16294a26420e3c63142108),(3,p 0x6b18)] ?_
  decide +kernel

theorem step30058 : Forces 14 118 11 [1,3,9,10,7,0,8,0,5,0,6,0,2] [] Required := by
  refine priced 58 [(4,p 0x1b358b366a925ca41c99062873103186),(2,p 0xd9ac59b29492a4a0e4473143188),(2,p 0x1b358b14a51321071e318a),(3,p 0x6b18)] ?_
  decide +kernel

theorem step30059 : Forces 14 118 11 [1,3,9,0,7,10,8,0,5,0,6,0,2] [] Required := by
  refine priced 10000 [(645,p 0x6cd62cd9aa497290712830941478e41862083102),(968,p 0x1b358b2e52924c841c2108),(484,p 0x6b18)] ?_
  decide +kernel

theorem step30060 : Forces 14 118 11 [1,3,9,0,7,0,8,10,5,0,6,0,2] [] Required := by
  refine priced 5001 [(341,p 0x6cd62cd9aa48b5205a8e4c931478c41852082902),(341,p 0x1b358b16a50f18c5162106),(227,p 0x1b358b14a5063182108)] ?_
  decide +kernel

theorem step30061 : Forces 14 118 11 [1,3,9,0,7,0,8,0,5,10,6,0,2] [] Required := by
  refine priced 58 [(4,p 0x6cd62c6b1435892e520e4c831478c41852082902),(2,p 0x366b16358a2a4a0e44731468841842082102),(2,p 0x1b358b26420e3c63142108),(3,p 0x6b18)] ?_
  decide +kernel

theorem step30062 : Forces 14 118 11 [1,3,9,0,7,0,8,0,5,0,6,10,2] [] Required := by
  refine collision 1 3 11 13 12 ?_
  decide +kernel

theorem step16282 : Forces 14 118 10 [1,3,9,0,7,0,8,0,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step30057 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step30058⟩, True.intro⟩, step30059⟩, True.intro⟩, step30060⟩, True.intro⟩, step30061⟩, True.intro⟩, step30062⟩, True.intro⟩
  decide +kernel

theorem step16283 : Forces 14 118 10 [1,3,0,9,7,0,8,0,5,0,6,0,2] [] Required := by
  refine priced 10000 [(847,p 0xd9ac59b35492e520e4c8314398834518828c2),(170,p 0xd9ac5972d49264a0e4c831439882c518828c2),(339,p 0xc6304210)] ?_
  decide +kernel

theorem step16284 : Forces 14 118 10 [1,3,0,0,7,9,8,0,5,0,6,0,2] [] Required := by
  refine priced 9999 [(238,p 0xd9ac59b35492e520e250612828f3c618830c2),(476,p 0xd9ac59b35492e520e250612828f34518828c2),(715,p 0x366b165ca524990838b1c318818c2)] ?_
  decide +kernel

theorem step16285 : Forces 14 118 10 [1,3,0,0,7,0,8,9,5,0,6,0,2] [] Required := by
  refine priced 13 [(1,p 0xd9ac59b354916a40b51c992628f2c518828c2),(1,p 0xd9ac58a52878c628b24318818c2)] ?_
  decide +kernel

theorem step16286 : Forces 14 118 10 [1,3,0,0,7,0,8,0,5,9,6,0,2] [] Required := by
  refine priced 58 [(4,p 0xd9ac58d6286b125ca41c990628f34518828c2),(2,p 0x6cd62c6b1454941c88e628d24418820c2),(2,p 0x366b164c841c78c62891c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step30063 : Forces 14 118 11 [1,3,0,0,7,0,8,0,5,0,6,9,2] [10] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step95581 : Forces 14 118 13 [1,3,10,0,7,0,8,0,5,0,6,9,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step95582 : Forces 14 118 13 [1,3,10,12,7,0,8,0,5,0,6,9,2] [] Required := by
  refine priced 58 [(4,p 0x366a925ca41c99062873103186),(2,p 0x1b29492a4a0e4473143188),(2,p 0x14a51321071e318a)] ?_
  decide +kernel

theorem step95583 : Forces 14 118 13 [1,3,10,0,7,12,8,0,5,0,6,9,2] [] Required := by
  refine priced 1 [(1,p 0x14a5084202108)] ?_
  decide +kernel

theorem step95584 : Forces 14 118 13 [1,3,10,0,7,0,8,12,5,0,6,9,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step95585 : Forces 14 118 13 [1,3,10,0,7,0,8,0,5,12,6,9,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step55438 : Forces 14 118 12 [1,3,10,0,7,0,8,0,5,0,6,9,2] [] Required := by
  refine splitGap ?_ step95581 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step95582⟩, True.intro⟩, step95583⟩, True.intro⟩, step95584⟩, True.intro⟩, step95585⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30064 : Forces 14 118 11 [1,3,10,0,7,0,8,0,5,0,6,9,2] [] Required := by
  refine advance 11 13 ?_ step55438
  decide +kernel

theorem step30065 : Forces 14 118 11 [1,3,0,10,7,0,8,0,5,0,6,9,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step30066 : Forces 14 118 11 [1,3,0,0,7,10,8,0,5,0,6,9,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step30067 : Forces 14 118 11 [1,3,0,0,7,0,8,10,5,0,6,9,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step30068 : Forces 14 118 11 [1,3,0,0,7,0,8,0,5,10,6,9,2] [] Required := by
  refine collision 8 10 10 12 15 ?_
  decide +kernel

theorem step16287 : Forces 14 118 10 [1,3,0,0,7,0,8,0,5,0,6,9,2] [] Required := by
  refine splitGap ?_ step30063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30064⟩, step30065⟩, True.intro⟩, step30066⟩, True.intro⟩, step30067⟩, True.intro⟩, step30068⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7917 : Forces 14 118 9 [1,3,0,0,7,0,8,0,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step16281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16282⟩, step16283⟩, True.intro⟩, step16284⟩, True.intro⟩, step16285⟩, True.intro⟩, step16286⟩, True.intro⟩, step16287⟩, True.intro⟩
  decide +kernel

theorem step7918 : Forces 14 118 9 [1,3,0,0,7,0,0,8,5,0,6,0,2] [] Required := by
  refine priced 10001 [(370,p 0x1b358b366a9235482e992628f34618830c2),(371,p 0x1b358b366a922d482a992628f2c518828c2),(740,p 0x366b16294a2268c628b1c318818c2)] ?_
  decide +kernel

theorem step7919 : Forces 14 118 9 [1,3,0,0,7,0,0,0,5,8,6,0,2] [] Required := by
  refine priced 58 [(4,p 0x1b358b1ac50d624baa990628f34518828c2),(2,p 0xd9ac58d628aa688e628d24418820c2),(2,p 0x6cd62c9a278c62891c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step16288 : Forces 14 118 10 [1,3,0,0,7,0,0,0,5,0,6,8,2] [9] Required := by
  refine priced 58 [(4,p 0x6cd524baa990628f34518828c2),(2,p 0x6ca524aa688e628d24418820c2),(2,p 0xa5289a278c62891c318818c2)] ?_
  decide +kernel

theorem step16289 : Forces 14 118 10 [1,3,9,0,7,0,0,0,5,0,6,8,2] [] Required := by
  refine priced 1 [(1,p 0x14a5113c63182108)] ?_
  decide +kernel

theorem step16290 : Forces 14 118 10 [1,3,0,9,7,0,0,0,5,0,6,8,2] [] Required := by
  refine collision 3 5 10 13 16 ?_
  decide +kernel

theorem step16291 : Forces 14 118 10 [1,3,0,0,7,9,0,0,5,0,6,8,2] [] Required := by
  refine collision 4 6 10 13 16 ?_
  decide +kernel

theorem step55439 : Forces 14 118 12 [1,3,0,0,7,0,9,0,5,0,6,8,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step55440 : Forces 14 118 12 [1,3,11,0,7,0,9,0,5,0,6,8,2] [] Required := by
  refine collision 1 3 10 12 14 ?_
  decide +kernel

theorem step95586 : Forces 14 118 13 [1,3,0,11,7,0,9,0,5,0,6,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step95587 : Forces 14 118 13 [1,3,12,11,7,0,9,0,5,0,6,8,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step95588 : Forces 14 118 13 [1,3,0,11,7,12,9,0,5,0,6,8,2] [] Required := by
  refine priced 10 [(1,p 0x6cd524b9283894184a0a34518828c2)] ?_
  decide +kernel

theorem step137693 : Forces 14 118 14 [1,3,0,11,7,0,9,12,5,0,6,8,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step137694 : Forces 14 118 14 [1,3,13,11,7,0,9,12,5,0,6,8,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step174851 : Forces 14 118 16 [1,3,0,11,7,13,9,12,5,0,6,8,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step174852 : Forces 14 118 16 [1,3,15,11,7,13,9,12,5,0,6,8,2] [] Required := by
  refine collision 2 4 6 9 26 ?_
  decide +kernel

theorem step174853 : Forces 14 118 16 [1,3,0,11,7,13,9,12,5,15,6,8,2] [] Required := by
  refine collision 3 6 9 13 31 ?_
  decide +kernel

theorem step163684 : Forces 14 118 15 [1,3,0,11,7,13,9,12,5,0,6,8,2] [] Required := by
  refine splitGap ?_ step174851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174852⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174853⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137695 : Forces 14 118 14 [1,3,0,11,7,13,9,12,5,0,6,8,2] [] Required := by
  refine advance 10 12 ?_ step163684
  decide +kernel

theorem step137696 : Forces 14 118 14 [1,3,0,11,7,0,9,12,5,13,6,8,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step95589 : Forces 14 118 13 [1,3,0,11,7,0,9,12,5,0,6,8,2] [] Required := by
  refine splitGap ?_ step137693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137694⟩, True.intro⟩, True.intro⟩, step137695⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137696⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95590 : Forces 14 118 13 [1,3,0,11,7,0,9,0,5,12,6,8,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step55441 : Forces 14 118 12 [1,3,0,11,7,0,9,0,5,0,6,8,2] [] Required := by
  refine splitGap ?_ step95586 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95587⟩, True.intro⟩, True.intro⟩, step95588⟩, True.intro⟩, step95589⟩, True.intro⟩, step95590⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95591 : Forces 14 118 13 [1,3,0,0,7,11,9,0,5,0,6,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step95592 : Forces 14 118 13 [1,3,12,0,7,11,9,0,5,0,6,8,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step95593 : Forces 14 118 13 [1,3,0,12,7,11,9,0,5,0,6,8,2] [] Required := by
  refine priced 10 [(1,p 0x6cd524b9283894184a0a34518828c2)] ?_
  decide +kernel

theorem step95594 : Forces 14 118 13 [1,3,0,0,7,11,9,12,5,0,6,8,2] [] Required := by
  refine priced 9999 [(833,p 0x366a922d4814a38f2c518828c2),(834,p 0x14a50b1c318818c2)] ?_
  decide +kernel

theorem step95595 : Forces 14 118 13 [1,3,0,0,7,11,9,0,5,12,6,8,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step55442 : Forces 14 118 12 [1,3,0,0,7,11,9,0,5,0,6,8,2] [] Required := by
  refine splitGap ?_ step95591 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95592⟩, step95593⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95594⟩, True.intro⟩, step95595⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55443 : Forces 14 118 12 [1,3,0,0,7,0,9,11,5,0,6,8,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step55444 : Forces 14 118 12 [1,3,0,0,7,0,9,0,5,11,6,8,2] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step30069 : Forces 14 118 11 [1,3,0,0,7,0,9,0,5,0,6,8,2] [] Required := by
  refine splitGap ?_ step55439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55440⟩, step55441⟩, True.intro⟩, step55442⟩, True.intro⟩, step55443⟩, True.intro⟩, step55444⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16292 : Forces 14 118 10 [1,3,0,0,7,0,9,0,5,0,6,8,2] [] Required := by
  refine advance 11 13 ?_ step30069
  decide +kernel

theorem step16293 : Forces 14 118 10 [1,3,0,0,7,0,0,9,5,0,6,8,2] [] Required := by
  refine collision 7 9 10 12 14 ?_
  decide +kernel

theorem step16294 : Forces 14 118 10 [1,3,0,0,7,0,0,0,5,9,6,8,2] [] Required := by
  refine collision 8 10 10 12 14 ?_
  decide +kernel

theorem step7920 : Forces 14 118 9 [1,3,0,0,7,0,0,0,5,0,6,8,2] [] Required := by
  refine splitGap ?_ step16288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16289⟩, step16290⟩, True.intro⟩, step16291⟩, step16292⟩, step16293⟩, True.intro⟩, step16294⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3339 : Forces 14 118 8 [1,3,0,0,7,0,0,0,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step7913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7914⟩, step7915⟩, True.intro⟩, step7916⟩, step7917⟩, step7918⟩, True.intro⟩, step7919⟩, True.intro⟩, step7920⟩, True.intro⟩
  decide +kernel

end Pure14L118
