import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step8308 : Forces 14 118 9 [1,3,0,7,0,0,0,0,6,0,5,0,2] [8] Required := by
  refine priced 58 [(4,p 0x366b166cd524baa9a2394834518828c2),(2,p 0x366b166ca524aa689e314824418820c2),(2,p 0x366b16294a2689e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step8309 : Forces 14 118 9 [1,3,8,7,0,0,0,0,6,0,5,0,2] [] Required := by
  refine priced 10002 [(517,p 0x1b358b366a925d54d11ca40c51852882942),(62,p 0x1b358b365a925534511ca40a51852882942),(27,p 0x1b358b365a9255344f18a40a51852882942),(418,p 0x366b166cb524aa689e3148),(27,p 0x366b166cb5249a679e3148),(10,p 0xd9ac58c5289a279a3148),(99,p 0xd9ac58b5289a279a2948),(275,p 0x366b16294a2689e314a),(89,p 0x366b16294a2689a314a),(10,p 0x366b16294a2289a294a),(179,p 0x1b358b2279a294a)] ?_
  decide +kernel

theorem step8310 : Forces 14 118 9 [1,3,0,7,8,0,0,0,6,0,5,0,2] [] Required := by
  refine priced 9 [(1,p 0x1b358b3662925d34c831439882c518828c2)] ?_
  decide +kernel

theorem step17086 : Forces 14 118 10 [1,3,0,7,0,8,0,0,6,0,5,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b366a925d524e622394834518828c2),(2,p 0x1b358b36529255320e61e314824418820c2),(2,p 0x1b358b14a513447398314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step17087 : Forces 14 118 10 [1,3,9,7,0,8,0,0,6,0,5,0,2] [] Required := by
  refine priced 10002 [(517,p 0xd9ac59b35492ea9273111ca40c51852882942),(62,p 0xd9ac59b2d492a99073111ca40a51852882942),(27,p 0xd9ac59b2d492a990730f18a40a51852882942),(418,p 0x1b358b365a9255320e61e3148),(27,p 0x1b358b365a924d31ce61e3148),(10,p 0x6cd62c62944d11ce61a3148),(99,p 0x6cd62c5a944d11ce61a2948),(275,p 0x1b358b14a513447398314a),(89,p 0x6cd62c52944c839c314a),(10,p 0x6cd62c529444839c294a),(179,p 0x366b1644739c294a)] ?_
  decide +kernel

theorem step17088 : Forces 14 118 10 [1,3,0,7,9,8,0,0,6,0,5,0,2] [] Required := by
  refine priced 10006 [(313,p 0xd9ac59b35492ea92730839439c834618830c2),(312,p 0xd9ac59b35492ea92730839439c834518828c2),(313,p 0xd9ac59b35492e992730839439c834518828c2)] ?_
  decide +kernel

theorem step31224 : Forces 14 118 11 [1,3,0,7,0,8,9,0,6,0,5,0,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ac59b35492e520e250622394834518828c2),(2,p 0xd9ac59b29492a4a0e21061e314824418820c2),(2,p 0x6cd62c52944c841c314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step31225 : Forces 14 118 11 [1,3,10,7,0,8,9,0,6,0,5,0,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step31226 : Forces 14 118 11 [1,3,0,7,10,8,9,0,6,0,5,0,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step31227 : Forces 14 118 11 [1,3,0,7,0,8,9,10,6,0,5,0,2] [] Required := by
  refine priced 9996 [(333,p 0x6cd62cd9aa48d5205a8e294626414834618830c2),(667,p 0x1b358b325a9229481e314824418820c2),(333,p 0xd9ac59729491e314824418820c2)] ?_
  decide +kernel

theorem step31228 : Forces 14 118 11 [1,3,0,7,0,8,9,0,6,10,5,0,2] [] Required := by
  refine priced 58 [(4,p 0x6cd62c6b1435892e520e250622394834518828c2),(2,p 0x366b16358a2a4a0e21061e314824418820c2),(2,p 0x366b164c841c314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step31229 : Forces 14 118 11 [1,3,0,7,0,8,9,0,6,0,5,10,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step17089 : Forces 14 118 10 [1,3,0,7,0,8,9,0,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step31224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31225⟩, True.intro⟩, step31226⟩, True.intro⟩, True.intro⟩, step31227⟩, True.intro⟩, step31228⟩, True.intro⟩, step31229⟩, True.intro⟩
  decide +kernel

theorem step31230 : Forces 14 118 11 [1,3,0,7,0,8,0,9,6,0,5,0,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ac59b354916a41524e622394834518828c2),(2,p 0xd9ac59b294914a41320e61e314824418820c2),(2,p 0x6cd62c5294447398314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step31231 : Forces 14 118 11 [1,3,10,7,0,8,0,9,6,0,5,0,2] [] Required := by
  refine priced 10002 [(517,p 0x6cd62cd9aa48b520a9273111ca40c51852882942),(62,p 0x6cd62cd96a48a52099073111ca40a51852882942),(27,p 0x6cd62cd96a48a520990730f18a40a51852882942),(418,p 0xd9ac59b2d4914a41320e61e3148),(27,p 0x6cd62cd96a4931ce61e3148),(10,p 0x1b358b18a5111ce61a3148),(99,p 0x1b358b16a5111ce61a2948),(275,p 0x6cd62c5294447398314a),(89,p 0x1b358b14a50839c314a),(10,p 0x1b358b14a50839c294a),(179,p 0xd9ac58739c294a)] ?_
  decide +kernel

theorem step31232 : Forces 14 118 11 [1,3,0,7,10,8,0,9,6,0,5,0,2] [] Required := by
  refine priced 10000 [(286,p 0x6cd62cd9aa48d520b94730939449c83c618830c2),(285,p 0x6cd62cd9aa48b520a92730839439c834618830c2),(286,p 0x6cd62cd98a48b520992730839439c834518828c2)] ?_
  decide +kernel

theorem step31233 : Forces 14 118 11 [1,3,0,7,0,8,10,9,6,0,5,0,2] [] Required := by
  refine priced 9996 [(333,p 0x6cd62cd9aa48d5205a8e294626414834618830c2),(667,p 0x1b358b325a9229481e314824418820c2),(333,p 0xd9ac59729491e314824418820c2)] ?_
  decide +kernel

theorem step31234 : Forces 14 118 11 [1,3,0,7,0,8,0,9,6,10,5,0,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step31235 : Forces 14 118 11 [1,3,0,7,0,8,0,9,6,0,5,10,2] [] Required := by
  refine collision 7 9 10 12 15 ?_
  decide +kernel

theorem step17090 : Forces 14 118 10 [1,3,0,7,0,8,0,9,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step31230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31231⟩, True.intro⟩, step31232⟩, True.intro⟩, step31233⟩, True.intro⟩, True.intro⟩, step31234⟩, True.intro⟩, step31235⟩, True.intro⟩
  decide +kernel

theorem step17091 : Forces 14 118 10 [1,3,0,7,0,8,0,0,6,9,5,0,2] [] Required := by
  refine priced 58 [(4,p 0xd9ac58d6286b125d524e622394834518828c2),(2,p 0x6cd62c6b1455320e61e314824418820c2),(2,p 0xd9ac593447398314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step31236 : Forces 14 118 11 [1,3,0,7,0,8,0,0,6,0,5,9,2] [10] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step31237 : Forces 14 118 11 [1,3,10,7,0,8,0,0,6,0,5,9,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step31238 : Forces 14 118 11 [1,3,0,7,10,8,0,0,6,0,5,9,2] [] Required := by
  refine priced 10000 [(172,p 0x1b354936a94730939441c834618830c2),(518,p 0x1b35492ea92730939439c834618830c2),(172,p 0x1b35492ea92730839439c834518828c2),(345,p 0x39ce)] ?_
  decide +kernel

theorem step98503 : Forces 14 118 13 [1,3,0,7,0,8,10,0,6,0,5,9,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step98504 : Forces 14 118 13 [1,3,12,7,0,8,10,0,6,0,5,9,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step98505 : Forces 14 118 13 [1,3,0,7,12,8,10,0,6,0,5,9,2] [] Required := by
  refine priced 10 [(1,p 0x6cd524b928389418420a34518828c2)] ?_
  decide +kernel

theorem step98506 : Forces 14 118 13 [1,3,0,7,0,8,10,12,6,0,5,9,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step98507 : Forces 14 118 13 [1,3,0,7,0,8,10,0,6,12,5,9,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step57527 : Forces 14 118 12 [1,3,0,7,0,8,10,0,6,0,5,9,2] [] Required := by
  refine splitGap ?_ step98503 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98504⟩, True.intro⟩, step98505⟩, True.intro⟩, True.intro⟩, step98506⟩, True.intro⟩, step98507⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31239 : Forces 14 118 11 [1,3,0,7,0,8,10,0,6,0,5,9,2] [] Required := by
  refine advance 11 13 ?_ step57527
  decide +kernel

theorem step31240 : Forces 14 118 11 [1,3,0,7,0,8,0,10,6,0,5,9,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step31241 : Forces 14 118 11 [1,3,0,7,0,8,0,0,6,10,5,9,2] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step17092 : Forces 14 118 10 [1,3,0,7,0,8,0,0,6,0,5,9,2] [] Required := by
  refine splitGap ?_ step31236 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31237⟩, True.intro⟩, step31238⟩, True.intro⟩, step31239⟩, step31240⟩, True.intro⟩, step31241⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8311 : Forces 14 118 9 [1,3,0,7,0,8,0,0,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step17086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17087⟩, True.intro⟩, step17088⟩, True.intro⟩, step17089⟩, step17090⟩, True.intro⟩, step17091⟩, True.intro⟩, step17092⟩, True.intro⟩
  decide +kernel

theorem step17093 : Forces 14 118 10 [1,3,0,7,0,0,8,0,6,0,5,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b366a925ca41c9a2394834518828c2),(2,p 0x1b358b36529254941c89e314824418820c2),(2,p 0x1b358b14a51321071e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step17094 : Forces 14 118 10 [1,3,9,7,0,0,8,0,6,0,5,0,2] [] Required := by
  refine priced 10002 [(517,p 0xd9ac59b35492e520e4d11ca40c51852882942),(62,p 0xd9ac59b2d492a4a0e4511ca40a51852882942),(27,p 0xd9ac59b2d492a4a0e44f18a40a51852882942),(418,p 0x1b358b365a9254941c89e3148),(27,p 0x1b358b365a924c941c79e3148),(10,p 0x6cd62c62944c841c79a3148),(99,p 0x6cd62c5a944c841c79a2948),(275,p 0x1b358b14a51321071e314a),(89,p 0x1b358b14a51321071a314a),(10,p 0x1b358b14a51121071a294a),(179,p 0x366b1621081a294a)] ?_
  decide +kernel

theorem step17095 : Forces 14 118 10 [1,3,0,7,9,0,8,0,6,0,5,0,2] [] Required := by
  refine priced 10001 [(556,p 0xd9ac59b35492e520e4c831439882c518828c2),(555,p 0xd9ac59b2d492a4a0e4c831439882c518828c2)] ?_
  decide +kernel

theorem step31242 : Forces 14 118 11 [1,3,0,7,0,9,8,0,6,0,5,0,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ac59b35492e520e250622394834518828c2),(2,p 0xd9ac59b29492a4a0e21061e314824418820c2),(2,p 0x6cd62c52944c841c314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step31243 : Forces 14 118 11 [1,3,10,7,0,9,8,0,6,0,5,0,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step31244 : Forces 14 118 11 [1,3,0,7,10,9,8,0,6,0,5,0,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step31245 : Forces 14 118 11 [1,3,0,7,0,9,8,10,6,0,5,0,2] [] Required := by
  refine priced 9996 [(333,p 0x6cd62cd9aa48d5205a8e294626414834618830c2),(667,p 0x1b358b325a9229481e314824418820c2),(333,p 0xd9ac59729491e314824418820c2)] ?_
  decide +kernel

theorem step31246 : Forces 14 118 11 [1,3,0,7,0,9,8,0,6,10,5,0,2] [] Required := by
  refine priced 58 [(4,p 0x6cd62c6b1435892e520e250622394834518828c2),(2,p 0x366b16358a2a4a0e21061e314824418820c2),(2,p 0x366b164c841c314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step31247 : Forces 14 118 11 [1,3,0,7,0,9,8,0,6,0,5,10,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step17096 : Forces 14 118 10 [1,3,0,7,0,9,8,0,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step31242 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31243⟩, True.intro⟩, step31244⟩, True.intro⟩, True.intro⟩, step31245⟩, True.intro⟩, step31246⟩, True.intro⟩, step31247⟩, True.intro⟩
  decide +kernel

theorem step31248 : Forces 14 118 11 [1,3,0,7,0,0,8,9,6,0,5,0,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ac59b354916a40a51c9a2394834518828c2),(2,p 0x6cd62cd94a48a52089e314824418820c2),(2,p 0x366b16294a1e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step31249 : Forces 14 118 11 [1,3,10,7,0,0,8,9,6,0,5,0,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step31250 : Forces 14 118 11 [1,3,0,7,10,0,8,9,6,0,5,0,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step31251 : Forces 14 118 11 [1,3,0,7,0,10,8,9,6,0,5,0,2] [] Required := by
  refine priced 9996 [(333,p 0x6cd62cd9aa48d5205a8e294626414834618830c2),(667,p 0x1b358b325a9229481e314824418820c2),(333,p 0xd9ac59729491e314824418820c2)] ?_
  decide +kernel

theorem step31252 : Forces 14 118 11 [1,3,0,7,0,0,8,9,6,10,5,0,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step31253 : Forces 14 118 11 [1,3,0,7,0,0,8,9,6,0,5,10,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step17097 : Forces 14 118 10 [1,3,0,7,0,0,8,9,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step31248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31249⟩, True.intro⟩, step31250⟩, step31251⟩, True.intro⟩, True.intro⟩, True.intro⟩, step31252⟩, True.intro⟩, step31253⟩, True.intro⟩
  decide +kernel

theorem step17098 : Forces 14 118 10 [1,3,0,7,0,0,8,0,6,9,5,0,2] [] Required := by
  refine priced 58 [(4,p 0xd9ac58d6286b125ca41c9a2394834518828c2),(2,p 0x6cd62c6b1454941c89e314824418820c2),(2,p 0xd9ac59321071e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step31254 : Forces 14 118 11 [1,3,0,7,0,0,8,0,6,0,5,9,2] [10] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step31255 : Forces 14 118 11 [1,3,10,7,0,0,8,0,6,0,5,9,2] [] Required := by
  refine collision 0 3 10 12 14 ?_
  decide +kernel

theorem step31256 : Forces 14 118 11 [1,3,0,7,10,0,8,0,6,0,5,9,2] [] Required := by
  refine priced 10000 [(556,p 0x1b35492e4a0e4c831439882c518828c2),(555,p 0x1b31492a4a0e4c831439882c518828c2),(556,p 0x4210)] ?_
  decide +kernel

theorem step98508 : Forces 14 118 13 [1,3,0,7,0,10,8,0,6,0,5,9,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step98509 : Forces 14 118 13 [1,3,12,7,0,10,8,0,6,0,5,9,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step139558 : Forces 14 118 14 [1,3,0,7,12,10,8,0,6,0,5,9,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step139559 : Forces 14 118 14 [1,3,13,7,12,10,8,0,6,0,5,9,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step139560 : Forces 14 118 14 [1,3,0,7,12,10,8,13,6,0,5,9,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step139561 : Forces 14 118 14 [1,3,0,7,12,10,8,0,6,13,5,9,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step98510 : Forces 14 118 13 [1,3,0,7,12,10,8,0,6,0,5,9,2] [] Required := by
  refine splitGap ?_ step139558 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step139559⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step139560⟩, True.intro⟩, step139561⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98511 : Forces 14 118 13 [1,3,0,7,0,10,8,12,6,0,5,9,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step98512 : Forces 14 118 13 [1,3,0,7,0,10,8,0,6,12,5,9,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step57528 : Forces 14 118 12 [1,3,0,7,0,10,8,0,6,0,5,9,2] [] Required := by
  refine splitGap ?_ step98508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98509⟩, True.intro⟩, step98510⟩, True.intro⟩, True.intro⟩, step98511⟩, True.intro⟩, step98512⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31257 : Forces 14 118 11 [1,3,0,7,0,10,8,0,6,0,5,9,2] [] Required := by
  refine advance 11 13 ?_ step57528
  decide +kernel

theorem step31258 : Forces 14 118 11 [1,3,0,7,0,0,8,10,6,0,5,9,2] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step31259 : Forces 14 118 11 [1,3,0,7,0,0,8,0,6,10,5,9,2] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step17099 : Forces 14 118 10 [1,3,0,7,0,0,8,0,6,0,5,9,2] [] Required := by
  refine splitGap ?_ step31254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31255⟩, True.intro⟩, step31256⟩, step31257⟩, True.intro⟩, step31258⟩, True.intro⟩, step31259⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step8312 : Forces 14 118 9 [1,3,0,7,0,0,8,0,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step17093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17094⟩, True.intro⟩, step17095⟩, step17096⟩, True.intro⟩, step17097⟩, True.intro⟩, step17098⟩, True.intro⟩, step17099⟩, True.intro⟩
  decide +kernel

theorem step17100 : Forces 14 118 10 [1,3,0,7,0,0,0,8,6,0,5,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b366a922d482a9a2394834518828c2),(2,p 0x1b358b36529229482689e314824418820c2),(2,p 0xd9ac58a52889e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step17101 : Forces 14 118 10 [1,3,9,7,0,0,0,8,6,0,5,0,2] [] Required := by
  refine priced 10002 [(517,p 0xd9ac59b354916a4154d11ca40c51852882942),(62,p 0xd9ac59b2d4914a4134511ca40a51852882942),(27,p 0xd9ac59b2d4914a41344f18a40a51852882942),(418,p 0x1b358b365a9229482689e3148),(27,p 0xd9ac59b2d492679e3148),(10,p 0x366b16314a2279a3148),(99,p 0x366b162d4a2279a2948),(275,p 0xd9ac58a52889e314a),(89,p 0xd9ac58a52889a314a),(10,p 0xd9ac58a52889a294a),(179,p 0x6cd62c79a294a)] ?_
  decide +kernel

theorem step17102 : Forces 14 118 10 [1,3,0,7,9,0,0,8,6,0,5,0,2] [] Required := by
  refine priced 10003 [(526,p 0xd9ac59b354916a4154c8314398834518828c2),(527,p 0xd9ac59b2d4916a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step31260 : Forces 14 118 11 [1,3,0,7,0,9,0,8,6,0,5,0,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ac59b354916a41524e622394834518828c2),(2,p 0xd9ac59b294914a41320e61e314824418820c2),(2,p 0x6cd62c5294447398314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step31261 : Forces 14 118 11 [1,3,10,7,0,9,0,8,6,0,5,0,2] [] Required := by
  refine collision 0 3 7 9 14 ?_
  decide +kernel

theorem step31262 : Forces 14 118 11 [1,3,0,7,10,9,0,8,6,0,5,0,2] [] Required := by
  refine priced 10000 [(286,p 0x6cd62cd9aa48d520b94730939449c83c618830c2),(285,p 0x6cd62cd9aa48b520a92730839439c834618830c2),(286,p 0x6cd62cd98a48b520992730839439c834518828c2)] ?_
  decide +kernel

theorem step31263 : Forces 14 118 11 [1,3,0,7,0,9,10,8,6,0,5,0,2] [] Required := by
  refine priced 9996 [(333,p 0x6cd62cd9aa48d5205a8e294626414834618830c2),(667,p 0x1b358b325a9229481e314824418820c2),(333,p 0xd9ac59729491e314824418820c2)] ?_
  decide +kernel

theorem step31264 : Forces 14 118 11 [1,3,0,7,0,9,0,8,6,10,5,0,2] [] Required := by
  refine priced 58 [(4,p 0x366b16358a1ac49524e622394834518828c2),(2,p 0x1b358b1ac51320e61e314824418820c2),(2,p 0x366b16447398314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step57529 : Forces 14 118 12 [1,3,0,7,0,9,0,8,6,0,5,10,2] [11] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step57530 : Forces 14 118 12 [1,3,11,7,0,9,0,8,6,0,5,10,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step57531 : Forces 14 118 12 [1,3,0,7,11,9,0,8,6,0,5,10,2] [] Required := by
  refine priced 9995 [(312,p 0xd9aa48b520a92730839441c834618830c2),(313,p 0xd9aa48b520a92730839439c834518828c2),(312,p 0xd9aa48b520992730839439c834518828c2),(625,p 0x39ce)] ?_
  decide +kernel

theorem step57532 : Forces 14 118 12 [1,3,0,7,0,9,11,8,6,0,5,10,2] [] Required := by
  refine priced 10004 [(439,p 0xd9aa48d5205a8e294626414834618830c2),(263,p 0x365a9229481e314824418820c2),(526,p 0x1729491a314824418820c2)] ?_
  decide +kernel

theorem step57533 : Forces 14 118 12 [1,3,0,7,0,9,0,8,6,11,5,10,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step31265 : Forces 14 118 11 [1,3,0,7,0,9,0,8,6,0,5,10,2] [] Required := by
  refine splitGap ?_ step57529 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57530⟩, True.intro⟩, step57531⟩, True.intro⟩, step57532⟩, True.intro⟩, True.intro⟩, step57533⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17103 : Forces 14 118 10 [1,3,0,7,0,9,0,8,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step31260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step31261⟩, True.intro⟩, step31262⟩, True.intro⟩, step31263⟩, True.intro⟩, True.intro⟩, step31264⟩, True.intro⟩, step31265⟩, True.intro⟩
  decide +kernel

theorem step17104 : Forces 14 118 10 [1,3,0,7,0,0,9,8,6,0,5,0,2] [] Required := by
  refine priced 10000 [(175,p 0xd9ac59b35491aa40b51caa6494834618830c2),(527,p 0xd9ac59b354916a40a51c9a239482c518828c2),(351,p 0x366b165ca52489a314824418820c2),(175,p 0x366b165ca52489a294824418820c2)] ?_
  decide +kernel

theorem step17105 : Forces 14 118 10 [1,3,0,7,0,0,0,8,6,9,5,0,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step17106 : Forces 14 118 10 [1,3,0,7,0,0,0,8,6,0,5,9,2] [] Required := by
  refine collision 7 9 10 12 14 ?_
  decide +kernel

theorem step8313 : Forces 14 118 9 [1,3,0,7,0,0,0,8,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step17100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17101⟩, True.intro⟩, step17102⟩, step17103⟩, step17104⟩, True.intro⟩, True.intro⟩, step17105⟩, True.intro⟩, step17106⟩, True.intro⟩
  decide +kernel

theorem step8314 : Forces 14 118 9 [1,3,0,7,0,0,0,0,6,8,5,0,2] [] Required := by
  refine priced 58 [(4,p 0x1b358b1ac50d624baa9a2394834518828c2),(2,p 0xd9ac58d628aa689e314824418820c2),(2,p 0x1b358b2689e314a1c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step17107 : Forces 14 118 10 [1,3,0,7,0,0,0,0,6,0,5,8,2] [9] Required := by
  refine priced 58 [(4,p 0x6cd524baa9a2394834518828c2),(2,p 0x6ca524aa689e314824418820c2),(2,p 0x294a2689e314a1c318818c2)] ?_
  decide +kernel

theorem step17108 : Forces 14 118 10 [1,3,9,7,0,0,0,0,6,0,5,8,2] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step17109 : Forces 14 118 10 [1,3,0,7,9,0,0,0,6,0,5,8,2] [] Required := by
  refine priced 10004 [(75,p 0x366a925d34c9314418834618830c2),(821,p 0x366a925d34c831439882c518828c2),(149,p 0x365a925534c731439882c518828c2),(373,p 0x133c631818c6)] ?_
  decide +kernel

theorem step57534 : Forces 14 118 12 [1,3,0,7,0,9,0,0,6,0,5,8,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step57535 : Forces 14 118 12 [1,3,11,7,0,9,0,0,6,0,5,8,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step57536 : Forces 14 118 12 [1,3,0,7,11,9,0,0,6,0,5,8,2] [] Required := by
  refine priced 10 [(1,p 0x1b35492e992730739439c834518828c2),(2,p 0x2239ce)] ?_
  decide +kernel

theorem step98513 : Forces 14 118 13 [1,3,0,7,0,9,11,0,6,0,5,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step98514 : Forces 14 118 13 [1,3,12,7,0,9,11,0,6,0,5,8,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step98515 : Forces 14 118 13 [1,3,0,7,12,9,11,0,6,0,5,8,2] [] Required := by
  refine priced 9 [(1,p 0x366a9254941c4a0c2c518828c2),(2,p 0x4210)] ?_
  decide +kernel

theorem step164908 : Forces 14 118 15 [1,3,0,7,0,9,11,12,6,0,5,8,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step164909 : Forces 14 118 15 [1,3,14,7,0,9,11,12,6,0,5,8,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step164910 : Forces 14 118 15 [1,3,0,7,14,9,11,12,6,0,5,8,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step164911 : Forces 14 118 15 [1,3,0,7,0,9,11,12,6,14,5,8,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step139562 : Forces 14 118 14 [1,3,0,7,0,9,11,12,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step164908 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164909⟩, True.intro⟩, step164910⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164911⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98516 : Forces 14 118 13 [1,3,0,7,0,9,11,12,6,0,5,8,2] [] Required := by
  refine advance 10 12 ?_ step139562
  decide +kernel

theorem step98517 : Forces 14 118 13 [1,3,0,7,0,9,11,0,6,12,5,8,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step57537 : Forces 14 118 12 [1,3,0,7,0,9,11,0,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step98513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98514⟩, True.intro⟩, step98515⟩, True.intro⟩, True.intro⟩, step98516⟩, True.intro⟩, step98517⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98518 : Forces 14 118 13 [1,3,0,7,0,9,0,11,6,0,5,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step98519 : Forces 14 118 13 [1,3,12,7,0,9,0,11,6,0,5,8,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step98520 : Forces 14 118 13 [1,3,0,7,12,9,0,11,6,0,5,8,2] [] Required := by
  refine priced 10 [(1,p 0xd9aa48b520992730839439c834518828c2),(1,p 0x39ce)] ?_
  decide +kernel

theorem step164912 : Forces 14 118 15 [1,3,0,7,0,9,12,11,6,0,5,8,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step164913 : Forces 14 118 15 [1,3,14,7,0,9,12,11,6,0,5,8,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step164914 : Forces 14 118 15 [1,3,0,7,14,9,12,11,6,0,5,8,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step164915 : Forces 14 118 15 [1,3,0,7,0,9,12,11,6,14,5,8,2] [] Required := by
  refine collision 6 9 9 13 29 ?_
  decide +kernel

theorem step139563 : Forces 14 118 14 [1,3,0,7,0,9,12,11,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step164912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164913⟩, True.intro⟩, step164914⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164915⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98521 : Forces 14 118 13 [1,3,0,7,0,9,12,11,6,0,5,8,2] [] Required := by
  refine advance 10 12 ?_ step139563
  decide +kernel

theorem step98522 : Forces 14 118 13 [1,3,0,7,0,9,0,11,6,12,5,8,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step57538 : Forces 14 118 12 [1,3,0,7,0,9,0,11,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step98518 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98519⟩, True.intro⟩, step98520⟩, True.intro⟩, step98521⟩, True.intro⟩, True.intro⟩, step98522⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57539 : Forces 14 118 12 [1,3,0,7,0,9,0,0,6,11,5,8,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step31266 : Forces 14 118 11 [1,3,0,7,0,9,0,0,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step57534 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57535⟩, True.intro⟩, step57536⟩, True.intro⟩, step57537⟩, step57538⟩, True.intro⟩, step57539⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17110 : Forces 14 118 10 [1,3,0,7,0,9,0,0,6,0,5,8,2] [] Required := by
  refine advance 11 13 ?_ step31266
  decide +kernel

theorem step57540 : Forces 14 118 12 [1,3,0,7,0,0,9,0,6,0,5,8,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step57541 : Forces 14 118 12 [1,3,11,7,0,0,9,0,6,0,5,8,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step98523 : Forces 14 118 13 [1,3,0,7,11,0,9,0,6,0,5,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step98524 : Forces 14 118 13 [1,3,12,7,11,0,9,0,6,0,5,8,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step98525 : Forces 14 118 13 [1,3,0,7,11,12,9,0,6,0,5,8,2] [] Required := by
  refine priced 9 [(1,p 0x366a9254941c4a0c2c518828c2),(2,p 0x4210)] ?_
  decide +kernel

theorem step98526 : Forces 14 118 13 [1,3,0,7,11,0,9,12,6,0,5,8,2] [] Required := by
  refine collision 3 5 7 9 18 ?_
  decide +kernel

theorem step98527 : Forces 14 118 13 [1,3,0,7,11,0,9,0,6,12,5,8,2] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step57542 : Forces 14 118 12 [1,3,0,7,11,0,9,0,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step98523 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98524⟩, True.intro⟩, True.intro⟩, step98525⟩, True.intro⟩, step98526⟩, True.intro⟩, step98527⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98528 : Forces 14 118 13 [1,3,0,7,0,11,9,0,6,0,5,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step98529 : Forces 14 118 13 [1,3,12,7,0,11,9,0,6,0,5,8,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step98530 : Forces 14 118 13 [1,3,0,7,12,11,9,0,6,0,5,8,2] [] Required := by
  refine priced 9 [(1,p 0x366a9254941c4a0c2c518828c2),(2,p 0x4210)] ?_
  decide +kernel

theorem step164916 : Forces 14 118 15 [1,3,0,7,0,11,9,12,6,0,5,8,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step164917 : Forces 14 118 15 [1,3,14,7,0,11,9,12,6,0,5,8,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step164918 : Forces 14 118 15 [1,3,0,7,14,11,9,12,6,0,5,8,2] [] Required := by
  refine collision 3 5 6 8 21 ?_
  decide +kernel

theorem step164919 : Forces 14 118 15 [1,3,0,7,0,11,9,12,6,14,5,8,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step139564 : Forces 14 118 14 [1,3,0,7,0,11,9,12,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step164916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164917⟩, True.intro⟩, step164918⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164919⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98531 : Forces 14 118 13 [1,3,0,7,0,11,9,12,6,0,5,8,2] [] Required := by
  refine advance 10 12 ?_ step139564
  decide +kernel

theorem step98532 : Forces 14 118 13 [1,3,0,7,0,11,9,0,6,12,5,8,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step57543 : Forces 14 118 12 [1,3,0,7,0,11,9,0,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step98528 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98529⟩, True.intro⟩, step98530⟩, True.intro⟩, True.intro⟩, step98531⟩, True.intro⟩, step98532⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98533 : Forces 14 118 13 [1,3,0,7,0,0,9,11,6,0,5,8,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step98534 : Forces 14 118 13 [1,3,12,7,0,0,9,11,6,0,5,8,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step164920 : Forces 14 118 15 [1,3,0,7,12,0,9,11,6,0,5,8,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step164921 : Forces 14 118 15 [1,3,14,7,12,0,9,11,6,0,5,8,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step164922 : Forces 14 118 15 [1,3,0,7,12,14,9,11,6,0,5,8,2] [] Required := by
  refine collision 4 6 6 9 26 ?_
  decide +kernel

theorem step164923 : Forces 14 118 15 [1,3,0,7,12,0,9,11,6,14,5,8,2] [] Required := by
  refine collision 3 5 9 11 19 ?_
  decide +kernel

theorem step139565 : Forces 14 118 14 [1,3,0,7,12,0,9,11,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step164920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164921⟩, True.intro⟩, True.intro⟩, step164922⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164923⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98535 : Forces 14 118 13 [1,3,0,7,12,0,9,11,6,0,5,8,2] [] Required := by
  refine advance 10 12 ?_ step139565
  decide +kernel

theorem step164924 : Forces 14 118 15 [1,3,0,7,0,12,9,11,6,0,5,8,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step164925 : Forces 14 118 15 [1,3,14,7,0,12,9,11,6,0,5,8,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step164926 : Forces 14 118 15 [1,3,0,7,14,12,9,11,6,0,5,8,2] [] Required := by
  refine collision 4 6 6 9 26 ?_
  decide +kernel

theorem step164927 : Forces 14 118 15 [1,3,0,7,0,12,9,11,6,14,5,8,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step139566 : Forces 14 118 14 [1,3,0,7,0,12,9,11,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step164924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164925⟩, True.intro⟩, step164926⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164927⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98536 : Forces 14 118 13 [1,3,0,7,0,12,9,11,6,0,5,8,2] [] Required := by
  refine advance 10 12 ?_ step139566
  decide +kernel

theorem step98537 : Forces 14 118 13 [1,3,0,7,0,0,9,11,6,12,5,8,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step57544 : Forces 14 118 12 [1,3,0,7,0,0,9,11,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step98533 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98534⟩, True.intro⟩, step98535⟩, step98536⟩, True.intro⟩, True.intro⟩, True.intro⟩, step98537⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57545 : Forces 14 118 12 [1,3,0,7,0,0,9,0,6,11,5,8,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step31267 : Forces 14 118 11 [1,3,0,7,0,0,9,0,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step57540 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57541⟩, True.intro⟩, step57542⟩, step57543⟩, True.intro⟩, step57544⟩, True.intro⟩, step57545⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17111 : Forces 14 118 10 [1,3,0,7,0,0,9,0,6,0,5,8,2] [] Required := by
  refine advance 11 13 ?_ step31267
  decide +kernel

theorem step17112 : Forces 14 118 10 [1,3,0,7,0,0,0,9,6,0,5,8,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step17113 : Forces 14 118 10 [1,3,0,7,0,0,0,0,6,9,5,8,2] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step8315 : Forces 14 118 9 [1,3,0,7,0,0,0,0,6,0,5,8,2] [] Required := by
  refine splitGap ?_ step17107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step17108⟩, True.intro⟩, step17109⟩, step17110⟩, step17111⟩, step17112⟩, True.intro⟩, step17113⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3455 : Forces 14 118 8 [1,3,0,7,0,0,0,0,6,0,5,0,2] [] Required := by
  refine splitGap ?_ step8308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step8309⟩, True.intro⟩, step8310⟩, step8311⟩, step8312⟩, step8313⟩, True.intro⟩, step8314⟩, True.intro⟩, step8315⟩, True.intro⟩
  decide +kernel

end Pure14L118
