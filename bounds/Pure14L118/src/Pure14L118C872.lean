import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step11295 : Forces 14 118 9 [1,0,0,0,6,0,4,0,7,0,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b6cd524b94839320c51e6962882),(2,p 0x1b6ca524a9283911cc51a4922082),(2,p 0x6ca528990838f18c51238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step39476 : Forces 14 118 11 [1,8,0,0,6,0,4,0,7,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c990628f34518828c2),(2,p 0xdb6529254941c88e628d24418820c2),(2,p 0x3652944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step75380 : Forces 14 118 12 [1,8,10,0,6,0,4,0,7,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step75381 : Forces 14 118 12 [1,8,10,11,6,0,4,0,7,0,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x6db35492a520e4c83143988),(1,p 0x36b94a49325071e398a)] ?_
  decide +kernel

theorem step75382 : Forces 14 118 12 [1,8,10,0,6,11,4,0,7,0,0,3,2] [] Required := by
  refine priced 5002 [(435,p 0x36d9aa495290712830941478c41852082902),(217,p 0xdae52924c841c2108)] ?_
  decide +kernel

theorem step75383 : Forces 14 118 12 [1,8,10,0,6,0,4,11,7,0,0,3,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step75384 : Forces 14 118 12 [1,8,10,0,6,0,4,0,7,11,0,3,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step122970 : Forces 14 118 13 [1,8,10,0,6,0,4,0,7,0,11,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step122971 : Forces 14 118 13 [1,8,10,12,6,0,4,0,7,0,11,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step122972 : Forces 14 118 13 [1,8,10,0,6,12,4,0,7,0,11,3,2] [] Required := by
  refine collision 5 7 10 13 16 ?_
  decide +kernel

theorem step122973 : Forces 14 118 13 [1,8,10,0,6,0,4,12,7,0,11,3,2] [] Required := by
  refine collision 6 8 10 13 16 ?_
  decide +kernel

theorem step122974 : Forces 14 118 13 [1,8,10,0,6,0,4,0,7,12,11,3,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step75385 : Forces 14 118 12 [1,8,10,0,6,0,4,0,7,0,11,3,2] [] Required := by
  refine splitGap ?_ step122970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122971⟩, True.intro⟩, step122972⟩, True.intro⟩, step122973⟩, True.intro⟩, step122974⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39477 : Forces 14 118 11 [1,8,10,0,6,0,4,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step75380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75381⟩, True.intro⟩, step75382⟩, True.intro⟩, step75383⟩, True.intro⟩, step75384⟩, step75385⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39478 : Forces 14 118 11 [1,8,0,10,6,0,4,0,7,0,0,3,2] [] Required := by
  refine priced 9998 [(227,p 0x6db35492a520e4c8314418834518828c2),(682,p 0x6db35492a520e4c831439882c518828c2),(227,p 0x6d92949264a0e44731431882c418820c2),(455,p 0xb5ac4210)] ?_
  decide +kernel

theorem step39479 : Forces 14 118 11 [1,8,0,0,6,10,4,0,7,0,0,3,2] [] Required := by
  refine priced 9997 [(658,p 0x6db35492e520e250612828f34518828c2),(131,p 0x6db35492a4a0e250610828f34518828c2),(264,p 0x1b5ca524990838b1c318818c2),(131,p 0x1b54a524990838b1c318818c2),(263,p 0x6d5294912840b1c318818c2)] ?_
  decide +kernel

theorem step39480 : Forces 14 118 11 [1,8,0,0,6,0,4,10,7,0,0,3,2] [] Required := by
  refine priced 10000 [(111,p 0x6db35491aa40d51c992629134518828c2),(778,p 0x6db354914a40a51c992628f2c518828c2),(222,p 0x6ca52878c628b1c318818c2),(222,p 0x1b294a0c630b1c318818c2),(556,p 0x18c6)] ?_
  decide +kernel

theorem step39481 : Forces 14 118 11 [1,8,0,0,6,0,4,0,7,10,0,3,2] [] Required := by
  refine priced 5002 [(156,p 0x6cd5a86ad254a41c992628f2c518828c2),(313,p 0x6cd5a86ad254a41c990628f2c518828c2),(156,p 0x3662d44c941c78e628b1c318818c2)] ?_
  decide +kernel

theorem step75386 : Forces 14 118 12 [1,8,0,0,6,0,4,0,7,0,10,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step122975 : Forces 14 118 13 [1,8,11,0,6,0,4,0,7,0,10,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c831478c41852082902),(2,p 0x1b29492a4a0e44731468841842082102),(2,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step122976 : Forces 14 118 13 [1,8,11,12,6,0,4,0,7,0,10,3,2] [] Required := by
  refine priced 9999 [(952,p 0x1b35492a520e4c83143988),(477,p 0x14a51321071e318a)] ?_
  decide +kernel

theorem step122977 : Forces 14 118 13 [1,8,11,0,6,12,4,0,7,0,10,3,2] [] Required := by
  refine priced 10003 [(667,p 0xd9aa495290712830941478c41852082902),(666,p 0x2e52924c841c2908),(667,p 0x2a529244841c2908)] ?_
  decide +kernel

theorem step122978 : Forces 14 118 13 [1,8,11,0,6,0,4,12,7,0,10,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step122979 : Forces 14 118 13 [1,8,11,0,6,0,4,0,7,12,10,3,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step75387 : Forces 14 118 12 [1,8,11,0,6,0,4,0,7,0,10,3,2] [] Required := by
  refine splitGap ?_ step122975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122976⟩, True.intro⟩, step122977⟩, True.intro⟩, step122978⟩, True.intro⟩, step122979⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75388 : Forces 14 118 12 [1,8,0,11,6,0,4,0,7,0,10,3,2] [] Required := by
  refine priced 10001 [(440,p 0x1b35492a520e4c8314398834518828c2),(549,p 0x1b35492a520e4c831439882c518828c2),(110,p 0x52944c941c398c24318818c2),(220,p 0x990838731818c6)] ?_
  decide +kernel

theorem step75389 : Forces 14 118 12 [1,8,0,0,6,11,4,0,7,0,10,3,2] [] Required := by
  refine collision 5 7 10 13 15 ?_
  decide +kernel

theorem step75390 : Forces 14 118 12 [1,8,0,0,6,0,4,11,7,0,10,3,2] [] Required := by
  refine collision 6 8 10 13 15 ?_
  decide +kernel

theorem step75391 : Forces 14 118 12 [1,8,0,0,6,0,4,0,7,11,10,3,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step39482 : Forces 14 118 11 [1,8,0,0,6,0,4,0,7,0,10,3,2] [] Required := by
  refine splitGap ?_ step75386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75387⟩, step75388⟩, True.intro⟩, step75389⟩, True.intro⟩, step75390⟩, True.intro⟩, step75391⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21207 : Forces 14 118 10 [1,8,0,0,6,0,4,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step39476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39477⟩, step39478⟩, True.intro⟩, step39479⟩, True.intro⟩, step39480⟩, True.intro⟩, step39481⟩, step39482⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11296 : Forces 14 118 9 [1,8,0,0,6,0,4,0,7,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step21207
  decide +kernel

theorem step11297 : Forces 14 118 9 [1,0,8,0,6,0,4,0,7,0,0,3,2] [] Required := by
  refine priced 13 [(1,p 0xdb66a9254a41c990628f1483162882),(1,p 0xdae52924c941c78e628b10830e1882)] ?_
  decide +kernel

theorem step11298 : Forces 14 118 9 [1,0,0,8,6,0,4,0,7,0,0,3,2] [] Required := by
  refine priced 10002 [(886,p 0xdb66a925ca41c99062873106962882),(127,p 0xdaa52924c941c88e62873105922082),(253,p 0x356b10840631838a1082)] ?_
  decide +kernel

theorem step11299 : Forces 14 118 9 [1,0,0,0,6,8,4,0,7,0,0,3,2] [] Required := by
  refine priced 10000 [(388,p 0xdb66a9254a41c520c25051e7962882),(116,p 0xdb66a9254941c4a0c25051e7962882),(387,p 0xdb66a9254941c4a0c25051e6922082),(156,p 0x6d5294926420e21061238e1882),(310,p 0x36529421081238a1082),(271,p 0xb94a50842038a1082),(310,p 0x5ca52838a1082),(620,p 0xa1082)] ?_
  decide +kernel

theorem step11300 : Forces 14 118 9 [1,0,0,0,6,0,4,8,7,0,0,3,2] [] Required := by
  refine priced 10001 [(71,p 0xdb66a92354816a39324c51e6962882),(709,p 0xdb66a922d4814a39324c51e6962882),(71,p 0xdb66a922d4814a39324c51e5962882),(142,p 0xd94a50f18c51638e1882),(142,p 0x36529418c61638e1882),(142,p 0x36529418c61238e1882),(283,p 0x38a1082)] ?_
  decide +kernel

theorem step11301 : Forces 14 118 9 [1,0,0,0,6,0,4,0,7,8,0,3,2] [] Required := by
  refine priced 10003 [(43,p 0xd9ab50d5a4d96839528c51e7962882),(827,p 0xd9ab50d5a4b94839320c51e6962882),(130,p 0xd9ab50d5a4a94839120c51648e1882),(348,p 0x631838a1082)] ?_
  decide +kernel

theorem step11302 : Forces 14 118 9 [1,0,0,0,6,0,4,0,7,0,8,3,2] [] Required := by
  refine priced 13 [(1,p 0x6cd524a94839320c51e5962882),(1,p 0x5ca524992838f1cc51648e1882)] ?_
  decide +kernel

theorem step4789 : Forces 14 118 8 [1,0,0,0,6,0,4,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step11295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11296⟩, step11297⟩, step11298⟩, True.intro⟩, step11299⟩, True.intro⟩, step11300⟩, True.intro⟩, step11301⟩, step11302⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11303 : Forces 14 118 9 [1,0,0,0,6,0,4,0,0,7,0,3,2] [8] Required := by
  refine priced 58 [(4,p 0x1b356a36b94839320c51e6962882),(2,p 0x1b356a2aa9283911cc51a4922082),(2,p 0x356b26990838f18c51238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step39483 : Forces 14 118 11 [1,8,0,0,6,0,4,0,0,7,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c990628f34518828c2),(2,p 0xd9ab51554941c88e628d24418820c2),(2,p 0x1ab5934c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step75392 : Forces 14 118 12 [1,8,10,0,6,0,4,0,0,7,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step75393 : Forces 14 118 12 [1,8,10,11,6,0,4,0,0,7,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x6cd5a8aaa4a0e4473143188)] ?_
  decide +kernel

theorem step122980 : Forces 14 118 13 [1,8,10,0,6,11,4,0,0,7,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step122981 : Forces 14 118 13 [1,8,10,12,6,11,4,0,0,7,0,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step155642 : Forces 14 118 14 [1,8,10,0,6,11,4,12,0,7,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step155643 : Forces 14 118 14 [1,8,10,13,6,11,4,12,0,7,0,3,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step155644 : Forces 14 118 14 [1,8,10,0,6,11,4,12,13,7,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0x1b356a1ab48b5a078c41852082902),(527,p 0xd9ab50d5a478a41842082102)] ?_
  decide +kernel

theorem step155645 : Forces 14 118 14 [1,8,10,0,6,11,4,12,0,7,13,3,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step122982 : Forces 14 118 13 [1,8,10,0,6,11,4,12,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step155642 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155643⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155644⟩, True.intro⟩, step155645⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122983 : Forces 14 118 13 [1,8,10,0,6,11,4,0,12,7,0,3,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step122984 : Forces 14 118 13 [1,8,10,0,6,11,4,0,0,7,12,3,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step75394 : Forces 14 118 12 [1,8,10,0,6,11,4,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step122980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122981⟩, True.intro⟩, True.intro⟩, True.intro⟩, step122982⟩, step122983⟩, True.intro⟩, step122984⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122985 : Forces 14 118 13 [1,8,10,0,6,0,4,11,0,7,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step122986 : Forces 14 118 13 [1,8,10,12,6,0,4,11,0,7,0,3,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step122987 : Forces 14 118 13 [1,8,10,0,6,12,4,11,0,7,0,3,2] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step122988 : Forces 14 118 13 [1,8,10,0,6,0,4,11,12,7,0,3,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step122989 : Forces 14 118 13 [1,8,10,0,6,0,4,11,0,7,12,3,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step75395 : Forces 14 118 12 [1,8,10,0,6,0,4,11,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step122985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122986⟩, True.intro⟩, step122987⟩, True.intro⟩, True.intro⟩, step122988⟩, True.intro⟩, step122989⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75396 : Forces 14 118 12 [1,8,10,0,6,0,4,0,11,7,0,3,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step75397 : Forces 14 118 12 [1,8,10,0,6,0,4,0,0,7,11,3,2] [] Required := by
  refine collision 1 3 9 11 18 ?_
  decide +kernel

theorem step39484 : Forces 14 118 11 [1,8,10,0,6,0,4,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step75392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75393⟩, True.intro⟩, step75394⟩, True.intro⟩, step75395⟩, step75396⟩, True.intro⟩, step75397⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39485 : Forces 14 118 11 [1,8,0,10,6,0,4,0,0,7,0,3,2] [] Required := by
  refine priced 34 [(1,p 0x6cd5a8daa520e4c831441882c518828c2),(2,p 0x6cd5a8daa520e44831439882c518828c2),(1,p 0x6cd5a8baa4a0e44831439882c418820c2)] ?_
  decide +kernel

theorem step39486 : Forces 14 118 11 [1,8,0,0,6,10,4,0,0,7,0,3,2] [] Required := by
  refine priced 9999 [(256,p 0x6cd5a8daa520e290612828f34518828c2),(513,p 0x6cd5a8daa520e250610828f34518828c2),(257,p 0x6cd5a8aa64a0e210610828b24318818c2),(256,p 0x366ad4553210710830b24318818c2)] ?_
  decide +kernel

theorem step75398 : Forces 14 118 12 [1,8,0,0,6,0,4,10,0,7,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step122990 : Forces 14 118 13 [1,8,11,0,6,0,4,10,0,7,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step122991 : Forces 14 118 13 [1,8,11,12,6,0,4,10,0,7,0,3,2] [] Required := by
  refine priced 10002 [(263,p 0x6cd5a8d9a940c49ca9262883103986),(790,p 0x366ad45ca4a0524e4483143988)] ?_
  decide +kernel

theorem step122992 : Forces 14 118 13 [1,8,11,0,6,12,4,10,0,7,0,3,2] [] Required := by
  refine priced 10004 [(108,p 0x1b356a366a50352714930a49489041872083902),(967,p 0x6cd5a8a94940a49c68a41842082102),(430,p 0x1b356a2a52502527162106)] ?_
  decide +kernel

theorem step122993 : Forces 14 118 13 [1,8,11,0,6,0,4,10,12,7,0,3,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step122994 : Forces 14 118 13 [1,8,11,0,6,0,4,10,0,7,12,3,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step75399 : Forces 14 118 12 [1,8,11,0,6,0,4,10,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step122990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122991⟩, True.intro⟩, step122992⟩, True.intro⟩, True.intro⟩, step122993⟩, True.intro⟩, step122994⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75400 : Forces 14 118 12 [1,8,0,11,6,0,4,10,0,7,0,3,2] [] Required := by
  refine priced 10003 [(385,p 0x366ad46ca4a0524e4c831441882c518828c2),(577,p 0x366ad46ca4a0524e44831439882c518828c2),(192,p 0x366ad454a4a04a4e44831439882c418820c2)] ?_
  decide +kernel

theorem step75401 : Forces 14 118 12 [1,8,0,0,6,11,4,10,0,7,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0x1b356a2a5250292712930f2c418820c2),(278,p 0x1b356a2a5250292712930d24418820c2),(556,p 0xd9ab515252812938b24318818c2)] ?_
  decide +kernel

theorem step75402 : Forces 14 118 12 [1,8,0,0,6,0,4,10,11,7,0,3,2] [] Required := by
  refine priced 10000 [(185,p 0xd9ab50d5a4a92628f2c518828c2),(556,p 0xd9ab50d5a4990628f2c518828c2),(370,p 0xd9ab50d5a4990628d2c418820c2)] ?_
  decide +kernel

theorem step75403 : Forces 14 118 12 [1,8,0,0,6,0,4,10,0,7,11,3,2] [] Required := by
  refine collision 6 8 10 12 14 ?_
  decide +kernel

theorem step39487 : Forces 14 118 11 [1,8,0,0,6,0,4,10,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step75398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step75399⟩, step75400⟩, True.intro⟩, step75401⟩, True.intro⟩, True.intro⟩, step75402⟩, True.intro⟩, step75403⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39488 : Forces 14 118 11 [1,8,0,0,6,0,4,0,10,7,0,3,2] [] Required := by
  refine priced 5002 [(156,p 0x6cd5a86ad254a41c992628f2c518828c2),(313,p 0x6cd5a86ad254a41c990628f2c518828c2),(156,p 0x3662d44c941c78e628b1c318818c2)] ?_
  decide +kernel

theorem step39489 : Forces 14 118 11 [1,8,0,0,6,0,4,0,0,7,10,3,2] [] Required := by
  refine priced 10002 [(333,p 0x1b54a41c890628f2c518828c2),(334,p 0x1b54a41c890628f2c418820c2),(666,p 0x154c841c78e628b24318818c2),(667,p 0x154c841c78c628b1c318818c2),(667,p 0x84202108)] ?_
  decide +kernel

theorem step21208 : Forces 14 118 10 [1,8,0,0,6,0,4,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step39483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39484⟩, step39485⟩, True.intro⟩, step39486⟩, True.intro⟩, step39487⟩, step39488⟩, True.intro⟩, step39489⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11304 : Forces 14 118 9 [1,8,0,0,6,0,4,0,0,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step21208
  decide +kernel

theorem step21209 : Forces 14 118 10 [1,0,8,0,6,0,4,0,0,7,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c990628f1883162882),(2,p 0xd9ab51554941c88e628d1083122082),(2,p 0x6ad64d321071e318a10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step75404 : Forces 14 118 12 [1,9,8,0,6,0,4,0,0,7,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step75405 : Forces 14 118 12 [1,9,8,11,6,0,4,0,0,7,0,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step75406 : Forces 14 118 12 [1,9,8,0,6,11,4,0,0,7,0,3,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step122995 : Forces 14 118 13 [1,9,8,0,6,0,4,11,0,7,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step122996 : Forces 14 118 13 [1,9,8,12,6,0,4,11,0,7,0,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step122997 : Forces 14 118 13 [1,9,8,0,6,12,4,11,0,7,0,3,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step122998 : Forces 14 118 13 [1,9,8,0,6,0,4,11,12,7,0,3,2] [] Required := by
  refine priced 9996 [(123,p 0x1b356a1ab48d5a06ace54a31488e41862083102),(741,p 0x6cd5a86ad24c831478a41852082902),(247,p 0xd9ab5111cc5162106)] ?_
  decide +kernel

theorem step122999 : Forces 14 118 13 [1,9,8,0,6,0,4,11,0,7,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step75407 : Forces 14 118 12 [1,9,8,0,6,0,4,11,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step122995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step122996⟩, True.intro⟩, step122997⟩, True.intro⟩, True.intro⟩, step122998⟩, True.intro⟩, step122999⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75408 : Forces 14 118 12 [1,9,8,0,6,0,4,0,11,7,0,3,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step75409 : Forces 14 118 12 [1,9,8,0,6,0,4,0,0,7,11,3,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step39490 : Forces 14 118 11 [1,9,8,0,6,0,4,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step75404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step75405⟩, True.intro⟩, step75406⟩, True.intro⟩, step75407⟩, step75408⟩, True.intro⟩, step75409⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21210 : Forces 14 118 10 [1,9,8,0,6,0,4,0,0,7,0,3,2] [] Required := by
  refine advance 0 2 ?_ step39490
  decide +kernel

theorem step21211 : Forces 14 118 10 [1,0,8,9,6,0,4,0,0,7,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c8314398818c3162882),(2,p 0x366ad4555250722398a18c4122082),(2,p 0x356b26990838f18c50e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step21212 : Forces 14 118 10 [1,0,8,0,6,9,4,0,0,7,0,3,2] [] Required := by
  refine priced 10002 [(667,p 0x6cd5a8daa520e290612828f1c83162882),(666,p 0x366ad4553210710830b10830e1882)] ?_
  decide +kernel

theorem step21213 : Forces 14 118 10 [1,0,8,0,6,0,4,9,0,7,0,3,2] [] Required := by
  refine priced 10000 [(513,p 0x6cd5a8d96940a49c990628f1883162882),(256,p 0x6cd5a8b94940a49c890628d1483162882),(513,p 0x6cd5a8a94940949c890628b14830e1882)] ?_
  decide +kernel

theorem step21214 : Forces 14 118 10 [1,0,8,0,6,0,4,0,9,7,0,3,2] [] Required := by
  refine priced 9998 [(690,p 0x6cd5a86ad25ca41c990628f1883162882),(344,p 0x6cd5a86ad254a41c990628d1483122082),(345,p 0x18c60a1082)] ?_
  decide +kernel

theorem step21215 : Forces 14 118 10 [1,0,8,0,6,0,4,0,0,7,9,3,2] [] Required := by
  refine priced 10001 [(714,p 0x1b54a41c990628f1483162882),(357,p 0x154c941c88e628b1083122082),(358,p 0x154c941c88e628b10830e1882),(357,p 0xa1082)] ?_
  decide +kernel

theorem step11305 : Forces 14 118 9 [1,0,8,0,6,0,4,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step21209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step21210⟩, True.intro⟩, step21211⟩, True.intro⟩, step21212⟩, True.intro⟩, step21213⟩, step21214⟩, True.intro⟩, step21215⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11306 : Forces 14 118 9 [1,0,0,8,6,0,4,0,0,7,0,3,2] [] Required := by
  refine priced 10003 [(787,p 0xd9ab51b5ca41c99062873106962882),(224,p 0xd9ab51754941c89062873105962882),(113,p 0x6cc5a8890838631838a1082)] ?_
  decide +kernel

theorem step11307 : Forces 14 118 9 [1,0,0,0,6,8,4,0,0,7,0,3,2] [] Required := by
  refine priced 10000 [(475,p 0xd9ab51b5ca41c520c29052279a3082),(118,p 0xd9ab51b5ca41c4a0c21051e6962882),(60,p 0xd9ab51554941c420c21051a58e1882),(297,p 0x366ad455321071648e1882),(89,p 0x3662d455321071238e1882),(296,p 0x3662d455121071238e1882)] ?_
  decide +kernel

theorem step11308 : Forces 14 118 9 [1,0,0,0,6,0,4,8,0,7,0,3,2] [] Required := by
  refine priced 7 [(1,p 0xd9ab517292814939120c51a5922082)] ?_
  decide +kernel

theorem step11309 : Forces 14 118 9 [1,0,0,0,6,0,4,0,8,7,0,3,2] [] Required := by
  refine priced 10003 [(43,p 0xd9ab50d5a4d96839528c51e7962882),(827,p 0xd9ab50d5a4b94839320c51e6962882),(130,p 0xd9ab50d5a4a94839120c51648e1882),(348,p 0x631838a1082)] ?_
  decide +kernel

theorem step11310 : Forces 14 118 9 [1,0,0,0,6,0,4,0,0,7,8,3,2] [] Required := by
  refine priced 10001 [(714,p 0x36a94839320c51e5962882),(357,p 0x2a99283911cc5164922082),(358,p 0x2a99283911cc51648e1882),(357,p 0xa1082)] ?_
  decide +kernel

theorem step4790 : Forces 14 118 8 [1,0,0,0,6,0,4,0,0,7,0,3,2] [] Required := by
  refine splitGap ?_ step11303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11304⟩, step11305⟩, step11306⟩, True.intro⟩, step11307⟩, True.intro⟩, step11308⟩, step11309⟩, True.intro⟩, step11310⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11311 : Forces 14 118 9 [1,0,0,0,6,0,4,0,0,0,7,3,2] [8] Required := by
  refine priced 58 [(4,p 0xdb6b94839320c51e6962882),(2,p 0xdaaa9283911cc51a4922082),(2,p 0xaa6990838f18c51238e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step11312 : Forces 14 118 9 [1,8,0,0,6,0,4,0,0,0,7,3,2] [] Required := by
  refine priced 20 [(1,p 0x6db54941c990628f2c518828c2),(2,p 0x6d54c941c78e628b24318818c2),(1,p 0x2a9a2420e18c61618c6),(2,p 0x26421018c61218c6)] ?_
  decide +kernel

theorem step11313 : Forces 14 118 9 [1,0,8,0,6,0,4,0,0,0,7,3,2] [] Required := by
  refine priced 10000 [(294,p 0x6db54a41c990628f1483162882),(294,p 0x6d54c941c88e628b1483122082),(588,p 0x6d54c941c78e628b14830e1882),(295,p 0x5d54c941c78e628b14830e1882),(588,p 0x5d54c941c78e628b10830e1882)] ?_
  decide +kernel

theorem step11314 : Forces 14 118 9 [1,0,0,8,6,0,4,0,0,0,7,3,2] [] Required := by
  refine priced 10003 [(417,p 0x6db5ca41c99062883106962882),(416,p 0x6db54a41c99062873105962882),(209,p 0x6d74c941c89062873105962882),(208,p 0x1344841c38a1082),(625,p 0xa1082)] ?_
  decide +kernel

theorem step11315 : Forces 14 118 9 [1,0,0,0,6,8,4,0,0,0,7,3,2] [] Required := by
  refine collision 5 7 10 13 12 ?_
  decide +kernel

theorem step11316 : Forces 14 118 9 [1,0,0,0,6,0,4,8,0,0,7,3,2] [] Required := by
  refine collision 6 8 10 13 12 ?_
  decide +kernel

theorem step11317 : Forces 14 118 9 [1,0,0,0,6,0,4,0,8,0,7,3,2] [] Required := by
  refine priced 10000 [(714,p 0x6cd524a94839320c51e5962882),(715,p 0x64a524992838f1cc51648e1882),(714,p 0x421018c61238a1082)] ?_
  decide +kernel

theorem step11318 : Forces 14 118 9 [1,0,0,0,6,0,4,0,0,8,7,3,2] [] Required := by
  refine priced 10001 [(714,p 0x36a94839320c51e5962882),(357,p 0x2a99283911cc5164922082),(358,p 0x2a99283911cc51648e1882),(357,p 0xa1082)] ?_
  decide +kernel

theorem step4791 : Forces 14 118 8 [1,0,0,0,6,0,4,0,0,0,7,3,2] [] Required := by
  refine splitGap ?_ step11311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step11312⟩, step11313⟩, step11314⟩, True.intro⟩, step11315⟩, True.intro⟩, step11316⟩, step11317⟩, step11318⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4792 : Forces 14 118 8 [1,0,0,0,0,6,4,0,0,0,0,3,2] [7] Required := by
  refine priced 58 [(4,p 0x36db6b94838941889e6962882),(2,p 0x36daaa92838841879a4922082),(2,p 0x1b5534c841c69238e1882),(3,p 0xa1082)] ?_
  decide +kernel

end Pure14L118
