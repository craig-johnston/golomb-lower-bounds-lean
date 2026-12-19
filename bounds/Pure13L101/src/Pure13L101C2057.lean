import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step97500 : Forces 13 101 10 [4,1,0,0,0,0,3,0,7,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f2c518828c2),(1,p 0x64c52499283913cd24418820c2),(1,p 0xc528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step97501 : Forces 13 101 10 [4,1,9,0,0,0,3,0,7,0,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x3262924c941c89e58841842082102),(1666,p 0x84206962108),(1667,p 0x294a)] ?_
  decide +kernel

theorem step163413 : Forces 13 101 11 [4,1,0,9,0,0,3,0,7,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step163414 : Forces 13 101 11 [4,1,10,9,0,0,3,0,7,0,6,2] [] Required := by
  refine priced 5001 [(278,p 0x193149264a0e44f18a40a51852882942),(833,p 0x3252924c941c79a2948),(278,p 0x21081a294a)] ?_
  decide +kernel

theorem step250324 : Forces 13 101 12 [4,1,0,9,10,0,3,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step250325 : Forces 13 101 12 [4,1,11,9,10,0,3,0,7,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step347263 : Forces 13 101 13 [4,1,0,9,10,11,3,0,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step347264 : Forces 13 101 13 [4,1,12,9,10,11,3,0,7,0,6,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step347265 : Forces 13 101 13 [4,1,0,9,10,11,3,12,7,0,6,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step347266 : Forces 13 101 13 [4,1,0,9,10,11,3,0,7,12,6,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step250326 : Forces 13 101 12 [4,1,0,9,10,11,3,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step347263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347264⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347265⟩, True.intro⟩, step347266⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250327 : Forces 13 101 12 [4,1,0,9,10,0,3,11,7,0,6,2] [] Required := by
  refine priced 10000 [(278,p 0xc98a48c520628e4c831439882c518828c2),(833,p 0xc98a48a520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step250328 : Forces 13 101 12 [4,1,0,9,10,0,3,0,7,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step163415 : Forces 13 101 11 [4,1,0,9,10,0,3,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step250324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250325⟩, True.intro⟩, True.intro⟩, step250326⟩, True.intro⟩, step250327⟩, True.intro⟩, step250328⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250329 : Forces 13 101 12 [4,1,0,9,0,10,3,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step250330 : Forces 13 101 12 [4,1,11,9,0,10,3,0,7,0,6,2] [] Required := by
  refine priced 10002 [(1429,p 0x193149264a0e21061e3148),(1428,p 0x529444841c294a),(1429,p 0x294a)] ?_
  decide +kernel

theorem step347267 : Forces 13 101 13 [4,1,0,9,11,10,3,0,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step347268 : Forces 13 101 13 [4,1,12,9,11,10,3,0,7,0,6,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step347269 : Forces 13 101 13 [4,1,0,9,11,10,3,12,7,0,6,2] [] Required := by
  refine priced 33 [(1,p 0x19314918a40c51c528c3c718838c2),(2,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step347270 : Forces 13 101 13 [4,1,0,9,11,10,3,0,7,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step250331 : Forces 13 101 12 [4,1,0,9,11,10,3,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step347267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347268⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347269⟩, True.intro⟩, step347270⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250332 : Forces 13 101 12 [4,1,0,9,0,10,3,11,7,0,6,2] [] Required := by
  refine priced 10002 [(714,p 0x64c524529029472239482c518820c2),(715,p 0x1931491e314824418820c2)] ?_
  decide +kernel

theorem step250333 : Forces 13 101 12 [4,1,0,9,0,10,3,0,7,11,6,2] [] Required := by
  refine priced 10002 [(333,p 0x2e520e250622394824418820c2),(1334,p 0x264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step163416 : Forces 13 101 11 [4,1,0,9,0,10,3,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step250329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250330⟩, True.intro⟩, step250331⟩, True.intro⟩, True.intro⟩, step250332⟩, True.intro⟩, step250333⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250334 : Forces 13 101 12 [4,1,0,9,0,0,3,10,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step250335 : Forces 13 101 12 [4,1,11,9,0,0,3,10,7,0,6,2] [] Required := by
  refine collision 2 4 6 9 20 ?_
  decide +kernel

theorem step250336 : Forces 13 101 12 [4,1,0,9,11,0,3,10,7,0,6,2] [] Required := by
  refine collision 3 5 6 9 20 ?_
  decide +kernel

theorem step347271 : Forces 13 101 13 [4,1,0,9,0,11,3,10,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step347272 : Forces 13 101 13 [4,1,12,9,0,11,3,10,7,0,6,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step347273 : Forces 13 101 13 [4,1,0,9,12,11,3,10,7,0,6,2] [] Required := by
  refine priced 33 [(1,p 0x19314918a40c51c528c3c718838c2),(2,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step347274 : Forces 13 101 13 [4,1,0,9,0,11,3,10,7,12,6,2] [] Required := by
  refine collision 6 9 9 12 20 ?_
  decide +kernel

theorem step250337 : Forces 13 101 12 [4,1,0,9,0,11,3,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step347271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347272⟩, True.intro⟩, step347273⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347274⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250338 : Forces 13 101 12 [4,1,0,9,0,0,3,10,7,11,6,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step163417 : Forces 13 101 11 [4,1,0,9,0,0,3,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step250334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250335⟩, True.intro⟩, step250336⟩, step250337⟩, True.intro⟩, True.intro⟩, True.intro⟩, step250338⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163418 : Forces 13 101 11 [4,1,0,9,0,0,3,0,7,10,6,2] [] Required := by
  refine priced 33 [(1,p 0x64c41c9a239482c518828c2),(4,p 0x4c941c89e314824418820c2)] ?_
  decide +kernel

theorem step97502 : Forces 13 101 10 [4,1,0,9,0,0,3,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step163413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163414⟩, True.intro⟩, step163415⟩, step163416⟩, True.intro⟩, step163417⟩, True.intro⟩, step163418⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163419 : Forces 13 101 11 [4,1,0,0,9,0,3,0,7,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step347275 : Forces 13 101 13 [4,1,10,0,9,0,3,0,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step347276 : Forces 13 101 13 [4,1,10,12,9,0,3,0,7,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step347277 : Forces 13 101 13 [4,1,10,0,9,12,3,0,7,0,6,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step347278 : Forces 13 101 13 [4,1,10,0,9,0,3,12,7,0,6,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step347279 : Forces 13 101 13 [4,1,10,0,9,0,3,0,7,12,6,2] [] Required := by
  refine priced 5 [(1,p 0x264a0e3c731458841842082102),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step250339 : Forces 13 101 12 [4,1,10,0,9,0,3,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step347275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step347276⟩, True.intro⟩, step347277⟩, True.intro⟩, step347278⟩, True.intro⟩, step347279⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163420 : Forces 13 101 11 [4,1,10,0,9,0,3,0,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step250339
  decide +kernel

theorem step250340 : Forces 13 101 12 [4,1,0,10,9,0,3,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step250341 : Forces 13 101 12 [4,1,11,10,9,0,3,0,7,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step347280 : Forces 13 101 13 [4,1,0,10,9,11,3,0,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step347281 : Forces 13 101 13 [4,1,12,10,9,11,3,0,7,0,6,2] [] Required := by
  refine collision 1 4 4 7 23 ?_
  decide +kernel

theorem step347282 : Forces 13 101 13 [4,1,0,10,9,11,3,12,7,0,6,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step347283 : Forces 13 101 13 [4,1,0,10,9,11,3,0,7,12,6,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step250342 : Forces 13 101 12 [4,1,0,10,9,11,3,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step347280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347281⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347282⟩, True.intro⟩, step347283⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250343 : Forces 13 101 12 [4,1,0,10,9,0,3,11,7,0,6,2] [] Required := by
  refine priced 10000 [(278,p 0xc98a48c520628e4c831439882c518828c2),(833,p 0xc98a48a520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step250344 : Forces 13 101 12 [4,1,0,10,9,0,3,0,7,11,6,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step163421 : Forces 13 101 11 [4,1,0,10,9,0,3,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step250340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250341⟩, True.intro⟩, True.intro⟩, step250342⟩, True.intro⟩, step250343⟩, True.intro⟩, step250344⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250345 : Forces 13 101 12 [4,1,0,0,9,10,3,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step431649 : Forces 13 101 15 [4,1,11,0,9,10,3,0,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step444313 : Forces 13 101 16 [4,1,11,14,9,10,3,0,7,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step444314 : Forces 13 101 16 [4,1,11,14,9,10,3,15,7,0,6,2] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step444315 : Forces 13 101 16 [4,1,11,14,9,10,3,0,7,15,6,2] [] Required := by
  refine collision 3 5 9 12 23 ?_
  decide +kernel

theorem step431650 : Forces 13 101 15 [4,1,11,14,9,10,3,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step444313 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444314⟩, True.intro⟩, step444315⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step444316 : Forces 13 101 16 [4,1,11,0,9,10,3,14,7,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step444317 : Forces 13 101 16 [4,1,11,15,9,10,3,14,7,0,6,2] [] Required := by
  refine collision 3 5 6 9 24 ?_
  decide +kernel

theorem step444318 : Forces 13 101 16 [4,1,11,0,9,10,3,14,7,15,6,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step431651 : Forces 13 101 15 [4,1,11,0,9,10,3,14,7,0,6,2] [] Required := by
  refine splitGap ?_ step444316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step444317⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444318⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step431652 : Forces 13 101 15 [4,1,11,0,9,10,3,0,7,14,6,2] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step402981 : Forces 13 101 14 [4,1,11,0,9,10,3,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step431649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step431650⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431651⟩, True.intro⟩, step431652⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347284 : Forces 13 101 13 [4,1,11,0,9,10,3,0,7,0,6,2] [] Required := by
  refine advance 5 7 ?_ step402981
  decide +kernel

theorem step250346 : Forces 13 101 12 [4,1,11,0,9,10,3,0,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step347284
  decide +kernel

theorem step347285 : Forces 13 101 13 [4,1,0,11,9,10,3,0,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step347286 : Forces 13 101 13 [4,1,12,11,9,10,3,0,7,0,6,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step347287 : Forces 13 101 13 [4,1,0,11,9,10,3,12,7,0,6,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step347288 : Forces 13 101 13 [4,1,0,11,9,10,3,0,7,12,6,2] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step250347 : Forces 13 101 12 [4,1,0,11,9,10,3,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step347285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347286⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347287⟩, True.intro⟩, step347288⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250348 : Forces 13 101 12 [4,1,0,0,9,10,3,11,7,0,6,2] [] Required := by
  refine priced 9996 [(508,p 0x64c5246290314714a3113c718830c2),(848,p 0xc94a48b1c318818c2),(169,p 0x48e18c4)] ?_
  decide +kernel

theorem step250349 : Forces 13 101 12 [4,1,0,0,9,10,3,0,7,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step163422 : Forces 13 101 11 [4,1,0,0,9,10,3,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step250345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250346⟩, step250347⟩, True.intro⟩, True.intro⟩, True.intro⟩, step250348⟩, True.intro⟩, step250349⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250350 : Forces 13 101 12 [4,1,0,0,9,0,3,10,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step250351 : Forces 13 101 12 [4,1,11,0,9,0,3,10,7,0,6,2] [] Required := by
  refine priced 9998 [(714,p 0xc98a48c520628e4c931478a41852082902),(1429,p 0x14a5073182108),(1428,p 0x2108)] ?_
  decide +kernel

theorem step250352 : Forces 13 101 12 [4,1,0,11,9,0,3,10,7,0,6,2] [] Required := by
  refine collision 3 5 6 9 20 ?_
  decide +kernel

theorem step250353 : Forces 13 101 12 [4,1,0,0,9,11,3,10,7,0,6,2] [] Required := by
  refine collision 4 6 6 9 20 ?_
  decide +kernel

theorem step250354 : Forces 13 101 12 [4,1,0,0,9,0,3,10,7,11,6,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step163423 : Forces 13 101 11 [4,1,0,0,9,0,3,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step250350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250351⟩, step250352⟩, True.intro⟩, step250353⟩, True.intro⟩, True.intro⟩, True.intro⟩, step250354⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163424 : Forces 13 101 11 [4,1,0,0,9,0,3,0,7,10,6,2] [] Required := by
  refine priced 8 [(1,p 0x4c941c78e628b24418818c2),(1,p 0x4c941c78e628b1c318818c2)] ?_
  decide +kernel

theorem step97503 : Forces 13 101 10 [4,1,0,0,9,0,3,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step163419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163420⟩, step163421⟩, True.intro⟩, step163422⟩, True.intro⟩, step163423⟩, True.intro⟩, step163424⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163425 : Forces 13 101 11 [4,1,0,0,0,9,3,0,7,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step163426 : Forces 13 101 11 [4,1,10,0,0,9,3,0,7,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x52942108162108)] ?_
  decide +kernel

theorem step163427 : Forces 13 101 11 [4,1,0,10,0,9,3,0,7,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step250355 : Forces 13 101 12 [4,1,0,0,10,9,3,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step250356 : Forces 13 101 12 [4,1,11,0,10,9,3,0,7,0,6,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step402982 : Forces 13 101 14 [4,1,0,11,10,9,3,0,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step402983 : Forces 13 101 14 [4,1,13,11,10,9,3,0,7,0,6,2] [] Required := by
  refine priced 20 [(1,p 0x64c524a9483894184a0a),(2,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step402984 : Forces 13 101 14 [4,1,0,11,10,9,3,13,7,0,6,2] [] Required := by
  refine priced 23 [(1,p 0x19314918a40c51c528c3c718830c2),(1,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step402985 : Forces 13 101 14 [4,1,0,11,10,9,3,0,7,13,6,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step347289 : Forces 13 101 13 [4,1,0,11,10,9,3,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step402982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step402983⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step402984⟩, True.intro⟩, step402985⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250357 : Forces 13 101 12 [4,1,0,11,10,9,3,0,7,0,6,2] [] Required := by
  refine advance 5 7 ?_ step347289
  decide +kernel

theorem step250358 : Forces 13 101 12 [4,1,0,0,10,9,3,11,7,0,6,2] [] Required := by
  refine priced 9996 [(508,p 0x64c5246290314714a3113c718830c2),(848,p 0xc94a48b1c318818c2),(169,p 0x48e18c4)] ?_
  decide +kernel

theorem step250359 : Forces 13 101 12 [4,1,0,0,10,9,3,0,7,11,6,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step163428 : Forces 13 101 11 [4,1,0,0,10,9,3,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step250355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250356⟩, step250357⟩, True.intro⟩, True.intro⟩, True.intro⟩, step250358⟩, True.intro⟩, step250359⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163429 : Forces 13 101 11 [4,1,0,0,0,9,3,10,7,0,6,2] [] Required := by
  refine priced 9999 [(147,p 0x19314918a40c51c628c4d33c718830c2),(1029,p 0x64c524529044d24418820c2),(589,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step163430 : Forces 13 101 11 [4,1,0,0,0,9,3,0,7,10,6,2] [] Required := by
  refine priced 10000 [(370,p 0x54941c4a0c3cd24418820c2),(1111,p 0x4c941c420c3cd24418820c2),(371,p 0x4c941c420c3cd1c318818c2)] ?_
  decide +kernel

theorem step97504 : Forces 13 101 10 [4,1,0,0,0,9,3,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step163425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163426⟩, step163427⟩, step163428⟩, True.intro⟩, True.intro⟩, step163429⟩, True.intro⟩, step163430⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97505 : Forces 13 101 10 [4,1,0,0,0,0,3,9,7,0,6,2] [] Required := by
  refine priced 9999 [(333,p 0x326292314818a3934d12c518828c2),(167,p 0x326292314816a3934cf2c518828c2),(167,p 0x326292314816a39344f2c518828c2),(166,p 0x3262922d4814a39344f2c518828c2),(834,p 0x14a50f2c91c318818c2)] ?_
  decide +kernel

theorem step97506 : Forces 13 101 10 [4,1,0,0,0,0,3,0,7,9,6,2] [] Required := by
  refine priced 10001 [(238,p 0xc98839344f2c518828c2),(238,p 0x99283913cb24418818c2),(1191,p 0x992838f3cb24418818c2),(238,p 0x992838f3cb1c318818c2),(952,p 0x6962108)] ?_
  decide +kernel

theorem step47566 : Forces 13 101 9 [4,1,0,0,0,0,3,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step97500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97501⟩, step97502⟩, step97503⟩, step97504⟩, True.intro⟩, step97505⟩, True.intro⟩, step97506⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20759 : Forces 13 101 8 [4,1,0,0,0,0,3,0,7,0,6,2] [] Required := by
  refine advance 10 12 ?_ step47566
  decide +kernel

theorem step97507 : Forces 13 101 10 [4,1,0,0,0,0,3,0,0,7,6,2] [9] Required := by
  refine priced 18 [(1,p 0x32c92839344f2c518828c2),(1,p 0x3299283913cd24418820c2),(1,p 0x26990838f34b1c318818c2)] ?_
  decide +kernel

theorem step97508 : Forces 13 101 10 [4,1,9,0,0,0,3,0,0,7,6,2] [] Required := by
  refine priced 8 [(1,p 0x1544841c79658841842082102),(3,p 0x1544841c7962108),(3,p 0x294a)] ?_
  decide +kernel

theorem step163431 : Forces 13 101 11 [4,1,0,9,0,0,3,0,0,7,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step163432 : Forces 13 101 11 [4,1,10,9,0,0,3,0,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step250360 : Forces 13 101 12 [4,1,0,9,10,0,3,0,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step250361 : Forces 13 101 12 [4,1,11,9,10,0,3,0,0,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x653250722398a),(2,p 0x1344841c398c)] ?_
  decide +kernel

theorem step347290 : Forces 13 101 13 [4,1,0,9,10,11,3,0,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step347291 : Forces 13 101 13 [4,1,12,9,10,11,3,0,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step347292 : Forces 13 101 13 [4,1,0,9,10,11,3,12,0,7,6,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step347293 : Forces 13 101 13 [4,1,0,9,10,11,3,0,12,7,6,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step250362 : Forces 13 101 12 [4,1,0,9,10,11,3,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step347290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347291⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step347292⟩, step347293⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347294 : Forces 13 101 13 [4,1,0,9,10,0,3,11,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step347295 : Forces 13 101 13 [4,1,12,9,10,0,3,11,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step347296 : Forces 13 101 13 [4,1,0,9,10,12,3,11,0,7,6,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step347297 : Forces 13 101 13 [4,1,0,9,10,0,3,11,12,7,6,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step250363 : Forces 13 101 12 [4,1,0,9,10,0,3,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step347294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347295⟩, True.intro⟩, True.intro⟩, step347296⟩, True.intro⟩, True.intro⟩, step347297⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347298 : Forces 13 101 13 [4,1,0,9,10,0,3,0,11,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step347299 : Forces 13 101 13 [4,1,12,9,10,0,3,0,11,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step347300 : Forces 13 101 13 [4,1,0,9,10,12,3,0,11,7,6,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step347301 : Forces 13 101 13 [4,1,0,9,10,0,3,12,11,7,6,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step250364 : Forces 13 101 12 [4,1,0,9,10,0,3,0,11,7,6,2] [] Required := by
  refine splitGap ?_ step347298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347299⟩, True.intro⟩, True.intro⟩, step347300⟩, True.intro⟩, step347301⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163433 : Forces 13 101 11 [4,1,0,9,10,0,3,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step250360 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250361⟩, True.intro⟩, True.intro⟩, step250362⟩, True.intro⟩, step250363⟩, step250364⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163434 : Forces 13 101 11 [4,1,0,9,0,10,3,0,0,7,6,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step163435 : Forces 13 101 11 [4,1,0,9,0,0,3,10,0,7,6,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step163436 : Forces 13 101 11 [4,1,0,9,0,0,3,0,10,7,6,2] [] Required := by
  refine priced 6 [(1,p 0x54941c89e314824418820c2)] ?_
  decide +kernel

theorem step97509 : Forces 13 101 10 [4,1,0,9,0,0,3,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step163431 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163432⟩, True.intro⟩, step163433⟩, step163434⟩, True.intro⟩, step163435⟩, step163436⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163437 : Forces 13 101 11 [4,1,0,0,9,0,3,0,0,7,6,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step163438 : Forces 13 101 11 [4,1,10,0,9,0,3,0,0,7,6,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step250365 : Forces 13 101 12 [4,1,0,10,9,0,3,0,0,7,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step250366 : Forces 13 101 12 [4,1,11,10,9,0,3,0,0,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x653250722398a),(2,p 0x1344841c398c)] ?_
  decide +kernel

theorem step250367 : Forces 13 101 12 [4,1,0,10,9,11,3,0,0,7,6,2] [] Required := by
  refine priced 2 [(1,p 0x55121070e18c4)] ?_
  decide +kernel

theorem step347302 : Forces 13 101 13 [4,1,0,10,9,0,3,11,0,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step347303 : Forces 13 101 13 [4,1,12,10,9,0,3,11,0,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step347304 : Forces 13 101 13 [4,1,0,10,9,12,3,11,0,7,6,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step347305 : Forces 13 101 13 [4,1,0,10,9,0,3,11,12,7,6,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step250368 : Forces 13 101 12 [4,1,0,10,9,0,3,11,0,7,6,2] [] Required := by
  refine splitGap ?_ step347302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347303⟩, True.intro⟩, True.intro⟩, step347304⟩, True.intro⟩, True.intro⟩, step347305⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step347306 : Forces 13 101 13 [4,1,0,10,9,0,3,0,11,7,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step347307 : Forces 13 101 13 [4,1,12,10,9,0,3,0,11,7,6,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step347308 : Forces 13 101 13 [4,1,0,10,9,12,3,0,11,7,6,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step347309 : Forces 13 101 13 [4,1,0,10,9,0,3,12,11,7,6,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step250369 : Forces 13 101 12 [4,1,0,10,9,0,3,0,11,7,6,2] [] Required := by
  refine splitGap ?_ step347306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347307⟩, True.intro⟩, True.intro⟩, step347308⟩, True.intro⟩, step347309⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163439 : Forces 13 101 11 [4,1,0,10,9,0,3,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step250365 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250366⟩, True.intro⟩, True.intro⟩, step250367⟩, True.intro⟩, step250368⟩, step250369⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163440 : Forces 13 101 11 [4,1,0,0,9,10,3,0,0,7,6,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step163441 : Forces 13 101 11 [4,1,0,0,9,0,3,10,0,7,6,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step163442 : Forces 13 101 11 [4,1,0,0,9,0,3,0,10,7,6,2] [] Required := by
  refine priced 8 [(1,p 0x4c941c78e628b24418818c2),(1,p 0x4c941c78e628b1c318818c2)] ?_
  decide +kernel

theorem step97510 : Forces 13 101 10 [4,1,0,0,9,0,3,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step163437 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163438⟩, step163439⟩, True.intro⟩, step163440⟩, True.intro⟩, step163441⟩, step163442⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97511 : Forces 13 101 10 [4,1,0,0,0,9,3,0,0,7,6,2] [] Required := by
  refine priced 10 [(1,p 0x194c941c420c3cd24418820c2),(1,p 0x55121071a58e18c4),(1,p 0x4d121071648e18c4),(1,p 0x132108162108)] ?_
  decide +kernel

theorem step97512 : Forces 13 101 10 [4,1,0,0,0,0,3,9,0,7,6,2] [] Required := by
  refine priced 9998 [(588,p 0x19312818939344f2c518828c2),(2353,p 0x94a479648e18c4),(1765,p 0x162108)] ?_
  decide +kernel

theorem step97513 : Forces 13 101 10 [4,1,0,0,0,0,3,0,9,7,6,2] [] Required := by
  refine priced 10001 [(238,p 0xc98839344f2c518828c2),(238,p 0x99283913cb24418818c2),(1191,p 0x992838f3cb24418818c2),(238,p 0x992838f3cb1c318818c2),(952,p 0x6962108)] ?_
  decide +kernel

theorem step47567 : Forces 13 101 9 [4,1,0,0,0,0,3,0,0,7,6,2] [] Required := by
  refine splitGap ?_ step97507 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97508⟩, step97509⟩, step97510⟩, step97511⟩, True.intro⟩, step97512⟩, step97513⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20760 : Forces 13 101 8 [4,1,0,0,0,0,3,0,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step47567
  decide +kernel

theorem step1094 : Forces 13 101 5 [0,1,4,0,0,0,3,0,0,0,0,2] [] Required := by
  refine priced 5 [(1,p 0x32cae99283913cb1483084107)] ?_
  decide +kernel

theorem step1095 : Forces 13 101 5 [0,1,0,4,0,0,3,0,0,0,0,2] [] Required := by
  refine priced 10000 [(345,p 0x32cb2c96839344829058a310b),(345,p 0x32cb2a9283913c729058a3109),(689,p 0x32cae99283913c62904883109),(345,p 0xc94a505),(690,p 0x16b585)] ?_
  decide +kernel

theorem step1096 : Forces 13 101 5 [0,1,0,0,4,0,3,0,0,0,0,2] [] Required := by
  refine priced 10000 [(833,p 0x32cb2a94839120c51e58a310b),(834,p 0x32caa992838f1cc5163863107),(1666,p 0x16b585)] ?_
  decide +kernel

theorem step1097 : Forces 13 101 5 [0,1,0,0,0,4,3,0,0,0,0,2] [] Required := by
  refine priced 9996 [(135,p 0x32cb2c98838c4189a2890310f),(135,p 0x32cb2c98838c4189a278e310f),(811,p 0x32cb2992838841879a4883109),(270,p 0x32caa89083884187923863107)] ?_
  decide +kernel

theorem step1098 : Forces 13 101 5 [0,1,0,0,0,0,3,4,0,0,0,2] [] Required := by
  refine priced 9999 [(97,p 0x32cb262503127269a258a310b),(419,p 0x32cb262503127228a258a310b),(129,p 0x32cae52502927227964883109),(903,p 0x32ca64a502527227964883107),(33,p 0x64c5285923863105),(32,p 0x64c5285884205),(32,p 0x316b0a5285)] ?_
  decide +kernel

theorem step1099 : Forces 13 101 5 [0,1,0,0,0,0,3,0,4,0,0,2] [] Required := by
  refine priced 10001 [(138,p 0x32c98a49931072a9a278e310d),(45,p 0x32c98a4992d072699e58a310b),(413,p 0x32c98a49529072689e58a310b),(276,p 0x32c98a4932507267964883109),(458,p 0x32c98a49325071e7964883107),(92,p 0x316b0a5285),(573,p 0x18b585)] ?_
  decide +kernel

theorem step1100 : Forces 13 101 5 [0,1,0,0,0,0,3,0,0,4,0,2] [] Required := by
  refine priced 9998 [(714,p 0x3262d465529072289e58a3109),(357,p 0x3262d465529072279a4883109),(358,p 0x3262d455121071e6963863107),(178,p 0x3262d455121071e5963863105),(357,p 0x3262d44d121071e5923863105)] ?_
  decide +kernel

theorem step3491 : Forces 13 101 6 [0,1,0,0,0,0,3,0,0,0,4,2] [5] Required := by
  refine priced 18 [(1,p 0x1965925072689e58a310b),(1,p 0x1965325072279a4883109),(1,p 0x194d321071e6963863107),(6,p 0x3)] ?_
  decide +kernel

theorem step3492 : Forces 13 101 6 [5,1,0,0,0,0,3,0,0,0,4,2] [] Required := by
  refine collision 0 2 10 12 6 ?_
  decide +kernel

theorem step3493 : Forces 13 101 6 [0,1,5,0,0,0,3,0,0,0,4,2] [] Required := by
  refine collision 1 3 10 12 6 ?_
  decide +kernel

theorem step3494 : Forces 13 101 6 [0,1,0,5,0,0,3,0,0,0,4,2] [] Required := by
  refine priced 10002 [(471,p 0xcb2c96839344829068a310b),(117,p 0xcb2b9283913c729058a3109),(118,p 0xcb299283913c72905883109),(118,p 0xcb299283913c62904883109),(117,p 0xcb299083913c62904883109),(353,p 0xcae99083913462904883109),(3530,p 0x3)] ?_
  decide +kernel

theorem step3495 : Forces 13 101 6 [0,1,0,0,5,0,3,0,0,0,4,2] [] Required := by
  refine priced 40 [(1,p 0xcb2c98839324c51e58a310b),(2,p 0xcb2a92839120c51e58a310b),(1,p 0xcb2992839120c51658a3107),(1,p 0xcaa992838f1cc5163863107),(1,p 0xcaa890838f1cc5163863107),(1,p 0x5),(14,p 0x3)] ?_
  decide +kernel

theorem step3496 : Forces 13 101 6 [0,1,0,0,0,5,3,0,0,0,4,2] [] Required := by
  refine priced 10000 [(86,p 0xcb2c98838c418ca68903111),(29,p 0xcb2c98838c4189a68903111),(86,p 0xcb2c98838c41899e78e310f),(891,p 0xcb2992838841879a4883109),(431,p 0x6534c841c6963863107),(3621,p 0x3)] ?_
  decide +kernel

theorem step3497 : Forces 13 101 6 [0,1,0,0,0,0,3,5,0,0,4,2] [] Required := by
  refine priced 9999 [(70,p 0xcb26250312732aa6890310f),(261,p 0xcb262503127268a258a310b),(255,p 0xcb2625025272689e58a310b),(376,p 0xcaa4a502527226964883109),(611,p 0x65325281e6963863107),(38,p 0x314a1e5963863105),(3516,p 0x3)] ?_
  decide +kernel

theorem step3498 : Forces 13 101 6 [0,1,0,0,0,0,3,0,5,0,4,2] [] Required := by
  refine priced 10001 [(435,p 0xc98a49929072699e68c310b),(217,p 0xc98a49525072679a58a3109),(218,p 0xc98a49525072679a4883109),(434,p 0xc98a49325071e7964883107),(1305,p 0x5),(2174,p 0x3)] ?_
  decide +kernel

theorem step3499 : Forces 13 101 6 [0,1,0,0,0,0,3,0,0,5,4,2] [] Required := by
  refine priced 10000 [(588,p 0x65929072289e58a3109),(588,p 0x5d521072279a4883109),(589,p 0x55121071e6963863107),(3529,p 0x3)] ?_
  decide +kernel

theorem step1101 : Forces 13 101 5 [0,1,0,0,0,0,3,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step3491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, step3492⟩, True.intro⟩, step3493⟩, step3494⟩, step3495⟩, step3496⟩, True.intro⟩, step3497⟩, step3498⟩, step3499⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1102 : Forces 13 101 5 [0,1,0,0,0,0,0,3,0,0,0,2] [4] Required := by
  refine priced 18 [(1,p 0x65964c4a09a689e58a310b),(1,p 0x6596494a09a279a4883109),(1,p 0x6594c94a089e6963863107),(6,p 0x3)] ?_
  decide +kernel

theorem step9257 : Forces 13 101 7 [4,1,0,0,0,0,0,3,0,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x32cb262504d344f2c518828c2),(1,p 0x32cb24a504d13cd24418820c2),(1,p 0x32ca64a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step9258 : Forces 13 101 7 [4,1,6,0,0,0,0,3,0,0,0,2] [] Required := by
  refine priced 10003 [(385,p 0x1965931282a9a268c41862082902),(192,p 0x196552928268a258a41852082102),(385,p 0x1965529282689e58841842082102),(192,p 0x1965529282689a58841842082102),(1538,p 0x65525291e6962108),(385,p 0x195494a479a294a),(385,p 0x294a1a294a)] ?_
  decide +kernel

end Pure13L101
