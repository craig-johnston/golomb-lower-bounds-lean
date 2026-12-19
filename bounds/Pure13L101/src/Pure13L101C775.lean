import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31654 : Forces 13 101 9 [1,0,0,0,0,7,6,0,4,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92838941889e5962882),(1,p 0x64c524992838841879a4922082),(1,p 0x62944c841c69638e1882)] ?_
  decide +kernel

theorem step122672 : Forces 13 101 11 [1,8,0,0,0,7,6,0,4,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step196270 : Forces 13 101 12 [1,8,10,0,0,7,6,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step285428 : Forces 13 101 13 [1,8,10,11,0,7,6,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step285429 : Forces 13 101 13 [1,8,10,11,12,7,6,0,4,0,2,3] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step285430 : Forces 13 101 13 [1,8,10,11,0,7,6,12,4,0,2,3] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step285431 : Forces 13 101 13 [1,8,10,11,0,7,6,0,4,12,2,3] [] Required := by
  refine collision 2 4 8 12 21 ?_
  decide +kernel

theorem step196271 : Forces 13 101 12 [1,8,10,11,0,7,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step285428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285429⟩, True.intro⟩, True.intro⟩, step285430⟩, True.intro⟩, step285431⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196272 : Forces 13 101 12 [1,8,10,0,11,7,6,0,4,0,2,3] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step285432 : Forces 13 101 13 [1,8,10,0,0,7,6,11,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482278a41852082902),(1,p 0x1931491e68841842082102),(1,p 0x314a1a2908)] ?_
  decide +kernel

theorem step412909 : Forces 13 101 15 [1,8,10,12,0,7,6,11,4,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step412910 : Forces 13 101 15 [1,8,10,12,14,7,6,11,4,0,2,3] [] Required := by
  refine collision 4 6 6 9 21 ?_
  decide +kernel

theorem step412911 : Forces 13 101 15 [1,8,10,12,0,7,6,11,4,14,2,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step366575 : Forces 13 101 14 [1,8,10,12,0,7,6,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step412909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412910⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412911⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285433 : Forces 13 101 13 [1,8,10,12,0,7,6,11,4,0,2,3] [] Required := by
  refine advance 5 7 ?_ step366575
  decide +kernel

theorem step285434 : Forces 13 101 13 [1,8,10,0,12,7,6,11,4,0,2,3] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step285435 : Forces 13 101 13 [1,8,10,0,0,7,6,11,4,12,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step196273 : Forces 13 101 12 [1,8,10,0,0,7,6,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step285432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step285433⟩, step285434⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285435⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196274 : Forces 13 101 12 [1,8,10,0,0,7,6,0,4,11,2,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step122673 : Forces 13 101 11 [1,8,10,0,0,7,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step196270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step196271⟩, step196272⟩, True.intro⟩, True.intro⟩, step196273⟩, True.intro⟩, step196274⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196275 : Forces 13 101 12 [1,8,0,10,0,7,6,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step285436 : Forces 13 101 13 [1,8,11,10,0,7,6,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step285437 : Forces 13 101 13 [1,8,11,10,12,7,6,0,4,0,2,3] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step285438 : Forces 13 101 13 [1,8,11,10,0,7,6,12,4,0,2,3] [] Required := by
  refine collision 1 4 5 9 29 ?_
  decide +kernel

theorem step285439 : Forces 13 101 13 [1,8,11,10,0,7,6,0,4,12,2,3] [] Required := by
  refine collision 2 4 8 12 21 ?_
  decide +kernel

theorem step196276 : Forces 13 101 12 [1,8,11,10,0,7,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step285436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285437⟩, True.intro⟩, True.intro⟩, step285438⟩, True.intro⟩, step285439⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285440 : Forces 13 101 13 [1,8,0,10,11,7,6,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step285441 : Forces 13 101 13 [1,8,12,10,11,7,6,0,4,0,2,3] [] Required := by
  refine collision 0 3 3 5 21 ?_
  decide +kernel

theorem step285442 : Forces 13 101 13 [1,8,0,10,11,7,6,12,4,0,2,3] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step285443 : Forces 13 101 13 [1,8,0,10,11,7,6,0,4,12,2,3] [] Required := by
  refine collision 3 5 8 12 21 ?_
  decide +kernel

theorem step196277 : Forces 13 101 12 [1,8,0,10,11,7,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step285440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285441⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285442⟩, True.intro⟩, step285443⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285444 : Forces 13 101 13 [1,8,0,10,0,7,6,11,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step285445 : Forces 13 101 13 [1,8,12,10,0,7,6,11,4,0,2,3] [] Required := by
  refine collision 0 3 6 9 21 ?_
  decide +kernel

theorem step285446 : Forces 13 101 13 [1,8,0,10,12,7,6,11,4,0,2,3] [] Required := by
  refine priced 10002 [(556,p 0x19314918a40c51c628c3c618830c2),(277,p 0x32629224318818c2)] ?_
  decide +kernel

theorem step285447 : Forces 13 101 13 [1,8,0,10,0,7,6,11,4,12,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step196278 : Forces 13 101 12 [1,8,0,10,0,7,6,11,4,0,2,3] [] Required := by
  refine splitGap ?_ step285444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285445⟩, True.intro⟩, step285446⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285447⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196279 : Forces 13 101 12 [1,8,0,10,0,7,6,0,4,11,2,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step122674 : Forces 13 101 11 [1,8,0,10,0,7,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step196275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196276⟩, True.intro⟩, step196277⟩, True.intro⟩, True.intro⟩, step196278⟩, True.intro⟩, step196279⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196280 : Forces 13 101 12 [1,8,0,0,10,7,6,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step285448 : Forces 13 101 13 [1,8,11,0,10,7,6,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step285449 : Forces 13 101 13 [1,8,11,12,10,7,6,0,4,0,2,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step412912 : Forces 13 101 15 [1,8,11,0,10,7,6,12,4,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step412913 : Forces 13 101 15 [1,8,11,14,10,7,6,12,4,0,2,3] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step412914 : Forces 13 101 15 [1,8,11,0,10,7,6,12,4,14,2,3] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step366576 : Forces 13 101 14 [1,8,11,0,10,7,6,12,4,0,2,3] [] Required := by
  refine splitGap ?_ step412912 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step412913⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412914⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285450 : Forces 13 101 13 [1,8,11,0,10,7,6,12,4,0,2,3] [] Required := by
  refine advance 5 7 ?_ step366576
  decide +kernel

theorem step285451 : Forces 13 101 13 [1,8,11,0,10,7,6,0,4,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step196281 : Forces 13 101 12 [1,8,11,0,10,7,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step285448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step285449⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285450⟩, True.intro⟩, step285451⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step285452 : Forces 13 101 13 [1,8,0,11,10,7,6,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step285453 : Forces 13 101 13 [1,8,12,11,10,7,6,0,4,0,2,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step285454 : Forces 13 101 13 [1,8,0,11,10,7,6,12,4,0,2,3] [] Required := by
  refine priced 23 [(1,p 0x19314918a40c51c5a8c3c618830c2),(1,p 0x64c524629034518828c2)] ?_
  decide +kernel

theorem step285455 : Forces 13 101 13 [1,8,0,11,10,7,6,0,4,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step196282 : Forces 13 101 12 [1,8,0,11,10,7,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step285452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285453⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285454⟩, True.intro⟩, step285455⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196283 : Forces 13 101 12 [1,8,0,0,10,7,6,11,4,0,2,3] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step196284 : Forces 13 101 12 [1,8,0,0,10,7,6,0,4,11,2,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step122675 : Forces 13 101 11 [1,8,0,0,10,7,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step196280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196281⟩, step196282⟩, True.intro⟩, True.intro⟩, True.intro⟩, step196283⟩, True.intro⟩, step196284⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196285 : Forces 13 101 12 [1,8,0,0,0,7,6,10,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step196286 : Forces 13 101 12 [1,8,11,0,0,7,6,10,4,0,2,3] [] Required := by
  refine collision 0 3 6 9 20 ?_
  decide +kernel

theorem step196287 : Forces 13 101 12 [1,8,0,11,0,7,6,10,4,0,2,3] [] Required := by
  refine priced 9997 [(256,p 0xc98a48c520628e31462649483c618830c2),(1026,p 0x1931491e314824418820c2),(513,p 0x529418c6)] ?_
  decide +kernel

theorem step196288 : Forces 13 101 12 [1,8,0,0,11,7,6,10,4,0,2,3] [] Required := by
  refine priced 25 [(1,p 0x64c5246290314718a3113c518828c2),(2,p 0xc96a48b24318818c2),(6,p 0x1218c6)] ?_
  decide +kernel

theorem step196289 : Forces 13 101 12 [1,8,0,0,0,7,6,10,4,11,2,3] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step122676 : Forces 13 101 11 [1,8,0,0,0,7,6,10,4,0,2,3] [] Required := by
  refine splitGap ?_ step196285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196286⟩, step196287⟩, step196288⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step196289⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122677 : Forces 13 101 11 [1,8,0,0,0,7,6,0,4,10,2,3] [] Required := by
  refine priced 3 [(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step67031 : Forces 13 101 10 [1,8,0,0,0,7,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step122672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step122673⟩, step122674⟩, step122675⟩, True.intro⟩, True.intro⟩, step122676⟩, True.intro⟩, step122677⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31655 : Forces 13 101 9 [1,8,0,0,0,7,6,0,4,0,2,3] [] Required := by
  refine advance 0 2 ?_ step67031
  decide +kernel

theorem step67032 : Forces 13 101 10 [1,0,8,0,0,7,6,0,4,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f1483162882),(1,p 0x3262924c941c420c3cd1083122082),(1,p 0xc528990838d14840e1882)] ?_
  decide +kernel

theorem step196290 : Forces 13 101 12 [1,9,8,0,0,7,6,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062278a41852082902),(1,p 0x193149264a0e21061e68841842082102),(1,p 0x18a51321071a2908)] ?_
  decide +kernel

theorem step196291 : Forces 13 101 12 [1,9,8,11,0,7,6,0,4,0,2,3] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c3c62902946)] ?_
  decide +kernel

theorem step196292 : Forces 13 101 12 [1,9,8,0,11,7,6,0,4,0,2,3] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step196293 : Forces 13 101 12 [1,9,8,0,0,7,6,11,4,0,2,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step196294 : Forces 13 101 12 [1,9,8,0,0,7,6,0,4,11,2,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step122678 : Forces 13 101 11 [1,9,8,0,0,7,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step196290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step196291⟩, step196292⟩, True.intro⟩, True.intro⟩, step196293⟩, True.intro⟩, step196294⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67033 : Forces 13 101 10 [1,9,8,0,0,7,6,0,4,0,2,3] [] Required := by
  refine advance 0 2 ?_ step122678
  decide +kernel

theorem step67034 : Forces 13 101 10 [1,0,8,9,0,7,6,0,4,0,2,3] [] Required := by
  refine priced 10002 [(833,p 0x193149264a0e25061e314818a3122082),(834,p 0x193149264a0e25061e294814a3122082)] ?_
  decide +kernel

theorem step122679 : Forces 13 101 11 [1,0,8,0,9,7,6,0,4,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step285456 : Forces 13 101 13 [1,10,8,0,9,7,6,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step285457 : Forces 13 101 13 [1,10,8,12,9,7,6,0,4,0,2,3] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928389418420a),(834,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step285458 : Forces 13 101 13 [1,10,8,0,9,7,6,12,4,0,2,3] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step285459 : Forces 13 101 13 [1,10,8,0,9,7,6,0,4,12,2,3] [] Required := by
  refine collision 1 3 8 11 18 ?_
  decide +kernel

theorem step196295 : Forces 13 101 12 [1,10,8,0,9,7,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step285456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step285457⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285458⟩, True.intro⟩, step285459⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122680 : Forces 13 101 11 [1,10,8,0,9,7,6,0,4,0,2,3] [] Required := by
  refine advance 0 2 ?_ step196295
  decide +kernel

theorem step122681 : Forces 13 101 11 [1,0,8,10,9,7,6,0,4,0,2,3] [] Required := by
  refine priced 10002 [(441,p 0x32629264941c4a0c25051a2082),(147,p 0x193149324a0e2506122082),(687,p 0x193149264a0e2106122082),(49,p 0x32629225080e1882),(147,p 0x2a529225080e1882)] ?_
  decide +kernel

theorem step122682 : Forces 13 101 11 [1,0,8,0,9,7,6,10,4,0,2,3] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step122683 : Forces 13 101 11 [1,0,8,0,9,7,6,0,4,10,2,3] [] Required := by
  refine collision 4 6 8 11 16 ?_
  decide +kernel

theorem step67035 : Forces 13 101 10 [1,0,8,0,9,7,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step122679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step122680⟩, True.intro⟩, step122681⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122682⟩, True.intro⟩, step122683⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67036 : Forces 13 101 10 [1,0,8,0,0,7,6,9,4,0,2,3] [] Required := by
  refine collision 5 7 7 9 13 ?_
  decide +kernel

theorem step67037 : Forces 13 101 10 [1,0,8,0,0,7,6,0,4,9,2,3] [] Required := by
  refine collision 5 7 8 10 13 ?_
  decide +kernel

theorem step31656 : Forces 13 101 9 [1,0,8,0,0,7,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step67032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step67033⟩, True.intro⟩, step67034⟩, step67035⟩, True.intro⟩, True.intro⟩, step67036⟩, True.intro⟩, step67037⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31657 : Forces 13 101 9 [1,0,0,8,0,7,6,0,4,0,2,3] [] Required := by
  refine priced 10003 [(714,p 0x3262925c941c4a0c3c72905922082),(715,p 0x3262924c941c4a0c3c72905922082)] ?_
  decide +kernel

theorem step67038 : Forces 13 101 10 [1,0,0,0,8,7,6,0,4,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c21051e5962882),(1,p 0x193149264a0e21061a4922082),(1,p 0x18a51321071638e1882)] ?_
  decide +kernel

theorem step196296 : Forces 13 101 12 [1,9,0,0,8,7,6,0,4,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step196297 : Forces 13 101 12 [1,9,11,0,8,7,6,0,4,0,2,3] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step285460 : Forces 13 101 13 [1,9,0,11,8,7,6,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step285461 : Forces 13 101 13 [1,9,12,11,8,7,6,0,4,0,2,3] [] Required := by
  refine collision 1 3 4 7 21 ?_
  decide +kernel

theorem step285462 : Forces 13 101 13 [1,9,0,11,8,7,6,12,4,0,2,3] [] Required := by
  refine priced 14 [(1,p 0x19314918a40c51c5a8c44618830c2)] ?_
  decide +kernel

theorem step285463 : Forces 13 101 13 [1,9,0,11,8,7,6,0,4,12,2,3] [] Required := by
  refine collision 4 7 8 12 21 ?_
  decide +kernel

theorem step196298 : Forces 13 101 12 [1,9,0,11,8,7,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step285460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step285461⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285462⟩, True.intro⟩, step285463⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step196299 : Forces 13 101 12 [1,9,0,0,8,7,6,11,4,0,2,3] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step196300 : Forces 13 101 12 [1,9,0,0,8,7,6,0,4,11,2,3] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step122684 : Forces 13 101 11 [1,9,0,0,8,7,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step196296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step196297⟩, step196298⟩, True.intro⟩, True.intro⟩, True.intro⟩, step196299⟩, True.intro⟩, step196300⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67039 : Forces 13 101 10 [1,9,0,0,8,7,6,0,4,0,2,3] [] Required := by
  refine advance 0 2 ?_ step122684
  decide +kernel

theorem step122685 : Forces 13 101 11 [1,0,9,0,8,7,6,0,4,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step285464 : Forces 13 101 13 [1,10,9,0,8,7,6,0,4,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step285465 : Forces 13 101 13 [1,10,9,12,8,7,6,0,4,0,2,3] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step285466 : Forces 13 101 13 [1,10,9,0,8,7,6,12,4,0,2,3] [] Required := by
  refine priced 34 [(1,p 0x19314918a40c51c78e41852082902),(1,p 0x19314918a40c51c78c41852082902),(1,p 0x19314918a40a51c78c41852082902)] ?_
  decide +kernel

theorem step285467 : Forces 13 101 13 [1,10,9,0,8,7,6,0,4,12,2,3] [] Required := by
  refine collision 4 7 8 12 21 ?_
  decide +kernel

theorem step196301 : Forces 13 101 12 [1,10,9,0,8,7,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step285464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step285465⟩, True.intro⟩, True.intro⟩, True.intro⟩, step285466⟩, True.intro⟩, step285467⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122686 : Forces 13 101 11 [1,10,9,0,8,7,6,0,4,0,2,3] [] Required := by
  refine advance 0 2 ?_ step196301
  decide +kernel

theorem step122687 : Forces 13 101 11 [1,0,9,10,8,7,6,0,4,0,2,3] [] Required := by
  refine priced 10002 [(441,p 0x32629264941c4a0c25051a2082),(147,p 0x193149324a0e2506122082),(687,p 0x193149264a0e2106122082),(49,p 0x32629225080e1882),(147,p 0x2a529225080e1882)] ?_
  decide +kernel

theorem step122688 : Forces 13 101 11 [1,0,9,0,8,7,6,10,4,0,2,3] [] Required := by
  refine priced 10000 [(1111,p 0x19314918a40f1883122082),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step122689 : Forces 13 101 11 [1,0,9,0,8,7,6,0,4,10,2,3] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step67040 : Forces 13 101 10 [1,0,9,0,8,7,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step122685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step122686⟩, True.intro⟩, step122687⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122688⟩, True.intro⟩, step122689⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67041 : Forces 13 101 10 [1,0,0,9,8,7,6,0,4,0,2,3] [] Required := by
  refine priced 10002 [(147,p 0x19314932620e2d0612828941079a3082),(735,p 0x64c52499283894185922082),(589,p 0x64c524992838841858e1882)] ?_
  decide +kernel

theorem step67042 : Forces 13 101 10 [1,0,0,0,8,7,6,9,4,0,2,3] [] Required := by
  refine collision 5 7 7 9 13 ?_
  decide +kernel

theorem step67043 : Forces 13 101 10 [1,0,0,0,8,7,6,0,4,9,2,3] [] Required := by
  refine collision 4 6 8 11 15 ?_
  decide +kernel

theorem step31658 : Forces 13 101 9 [1,0,0,0,8,7,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step67038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step67039⟩, step67040⟩, step67041⟩, True.intro⟩, True.intro⟩, True.intro⟩, step67042⟩, True.intro⟩, step67043⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31659 : Forces 13 101 9 [1,0,0,0,0,7,6,8,4,0,2,3] [] Required := by
  refine priced 10000 [(345,p 0x19314918a40b51c99e6922082),(1034,p 0x64c52479a4922082),(690,p 0x69238a1082)] ?_
  decide +kernel

theorem step31660 : Forces 13 101 9 [1,0,0,0,0,7,6,0,4,8,2,3] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step14296 : Forces 13 101 8 [1,0,0,0,0,7,6,0,4,0,2,3] [] Required := by
  refine splitGap ?_ step31654 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step31655⟩, step31656⟩, step31657⟩, step31658⟩, True.intro⟩, True.intro⟩, step31659⟩, True.intro⟩, step31660⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14297 : Forces 13 101 8 [1,0,0,0,0,0,6,7,4,0,2,3] [] Required := by
  refine priced 10000 [(667,p 0x64c524629031472699e5962882),(166,p 0x64c524629031472699e5922082),(334,p 0x2259248e1882),(333,p 0x1e59238e1882),(500,p 0x59238a1082)] ?_
  decide +kernel

theorem step14298 : Forces 13 101 8 [1,0,0,0,0,0,6,0,4,7,2,3] [] Required := by
  refine priced 10002 [(139,p 0x193107329a27962882),(278,p 0x1525072279e58e1882),(1944,p 0x1321071e69638e1882)] ?_
  decide +kernel

theorem step6766 : Forces 13 101 7 [1,0,0,0,0,0,0,6,4,0,2,3] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c5209a689a5962882),(555,p 0xc98a48c5209a689a5922082),(1111,p 0x79a59238a1082)] ?_
  decide +kernel

theorem step6767 : Forces 13 101 7 [1,0,0,0,0,0,0,0,4,6,2,3] [] Required := by
  refine priced 18 [(1,p 0x329a689e5962882),(1,p 0x269a279a4922082),(1,p 0x2689e69638e1882)] ?_
  decide +kernel

theorem step907 : Forces 13 101 5 [1,0,0,0,0,0,0,0,0,4,2,3] [] Required := by
  refine priced 10000 [(89,p 0xcb2aa289e6922082),(357,p 0xcb2aa289e5922082),(90,p 0xcae9a289e5922082),(89,p 0xcae9a279a5922082),(89,p 0xcae8a279a5922082),(268,p 0xcaa8a279a58e1882),(625,p 0xba289e69648e1882),(1072,p 0x2279a59238a1082)] ?_
  decide +kernel

theorem step180 : Forces 13 101 4 [1,0,0,0,0,0,0,0,0,0,0,2] [3] Required := by
  refine priced 18 [(1,p 0xcb2cb29a689e5962882),(1,p 0xcb2ca69a279a4922082),(1,p 0xcb29a689e69638e1882)] ?_
  decide +kernel

theorem step2787 : Forces 13 101 6 [1,3,0,0,0,0,0,0,0,0,0,2] [5] Required := by
  refine priced 18 [(1,p 0x6596594d344f2c518828c2),(1,p 0x6596534d13cd24418820c2),(1,p 0x6594d344f34b1c318818c2)] ?_
  decide +kernel

theorem step6768 : Forces 13 101 7 [1,3,5,0,0,0,0,0,0,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x32cb2ca69a278a41852082902),(1,p 0x32cb29a689e68841842082102),(1,p 0x32ca69a279a2908)] ?_
  decide +kernel

theorem step6769 : Forces 13 101 7 [1,3,5,6,0,0,0,0,0,0,0,2] [] Required := by
  refine priced 9999 [(251,p 0x196596554d118a40c51862882942),(171,p 0x196596534d118a40c51862882942),(251,p 0x1965955344f14a40a51852882942),(164,p 0xcb2ca69a278a520528c2944),(178,p 0x32caa9a689e2948),(105,p 0x32caa9a289a2948),(171,p 0xcb2aa68a2314a),(181,p 0xcb2aa689e314a),(101,p 0xcb29a689e314a),(4,p 0xcb29a289e314a),(177,p 0xcae9a289e314a),(321,p 0x18b5894a479a294a)] ?_
  decide +kernel

theorem step6770 : Forces 13 101 7 [1,3,5,0,6,0,0,0,0,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x1965955344831468a41852082902),(1,p 0x6554d13c63182108),(2,p 0x2eaa689e318c)] ?_
  decide +kernel

end Pure13L101
