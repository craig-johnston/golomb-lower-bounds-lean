import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7618 : Forces 14 118 9 [1,3,0,0,0,7,0,5,6,0,0,0,2] [8] Required := by
  refine priced 58 [(4,p 0x36db66a922d482a49cc44f34518828c2),(2,p 0x36db6529229482641cc3cd24418820c2),(2,p 0x6db294a2239cc3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step7619 : Forces 14 118 9 [1,3,8,0,0,7,0,5,6,0,0,0,2] [] Required := by
  refine collision 1 3 7 9 11 ?_
  decide +kernel

theorem step7620 : Forces 14 118 9 [1,3,0,8,0,7,0,5,6,0,0,0,2] [] Required := by
  refine priced 10002 [(333,p 0x1b6db35491aa41728e626414834618830c2),(167,p 0x1b6db35491aa41528e622414834618830c2),(667,p 0x1b6d7294914a41320e61a314824418820c2),(1000,p 0x325ad6)] ?_
  decide +kernel

theorem step7621 : Forces 14 118 9 [1,3,0,0,8,7,0,5,6,0,0,0,2] [] Required := by
  refine priced 10000 [(142,p 0x1b6db35491aa41728e614729134618830c2),(284,p 0x1b6db35491aa41524e612729134618830c2),(141,p 0x1b6db35491aa41524e612728f34618830c2),(142,p 0x1b6db354918a41524e612728d34618830c2),(497,p 0x1b6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step7622 : Forces 14 118 9 [1,3,0,0,0,7,8,5,6,0,0,0,2] [] Required := by
  refine priced 9999 [(204,p 0x1b6db35491aa40d51c6a8c5d544818840c2),(816,p 0x6db6ca52452903cd24418820c2),(409,p 0xdb652943491c318818c2)] ?_
  decide +kernel

theorem step7623 : Forces 14 118 9 [1,3,0,0,0,7,0,5,6,8,0,0,2] [] Required := by
  refine priced 10001 [(617,p 0x1b6cd5a86ad235682e51cc4cf34618830c2),(124,p 0x1b6cd5a86ad235682a51cc3cd34518828c2),(123,p 0x6db2d6a2a49cc34924418820c2)] ?_
  decide +kernel

theorem step15702 : Forces 14 118 10 [1,3,0,0,0,7,0,5,6,0,8,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b366a922d482a49cc44f34518828c2),(2,p 0x1b358b36529229482641cc3cd24418820c2),(2,p 0x366b16294a2239cc3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step15703 : Forces 14 118 10 [1,3,9,0,0,7,0,5,6,0,8,0,2] [] Required := by
  refine priced 10000 [(490,p 0xd9ac59b35491aa41524e62678c41862083102),(588,p 0xd9ac5972d4914a41320e61a58841842082102),(491,p 0x1b358b14a5111ce61a2108),(196,p 0x6cd62c52941ce71a2108)] ?_
  decide +kernel

theorem step15704 : Forces 14 118 10 [1,3,0,9,0,7,0,5,6,0,8,0,2] [] Required := by
  refine priced 10003 [(321,p 0xd9ac59b35491aa41728e626414834618830c2),(149,p 0xd9ac59b354916a41524e626414834618830c2),(43,p 0xd9ac5972d4914a41324e61e314824418820c2),(641,p 0xd9ac5972d4914a41320e61a314824418820c2),(43,p 0x6cd62cb94a49320e61a314824418820c2)] ?_
  decide +kernel

theorem step15705 : Forces 14 118 10 [1,3,0,0,9,7,0,5,6,0,8,0,2] [] Required := by
  refine priced 10002 [(43,p 0xd9ac59b35491aa41728e612729134618830c2),(433,p 0xd9ac59b35491aa41728e612728f34618830c2),(217,p 0xd9ac59b354916a41324e612728f34618830c2),(43,p 0xd9ac59b2d4914a41324e612728f34618830c2),(390,p 0xd9ac58a52888e73091c318818c2)] ?_
  decide +kernel

theorem step15706 : Forces 14 118 10 [1,3,0,0,0,7,9,5,6,0,8,0,2] [] Required := by
  refine priced 10000 [(247,p 0xd9ac59b35491aa40c51c5a8c5533c718838c2),(864,p 0x366b166ca52452903cd24418820c2),(370,p 0x6cd62c52943491c318818c2)] ?_
  decide +kernel

theorem step15707 : Forces 14 118 10 [1,3,0,0,0,7,0,5,6,9,8,0,2] [] Required := by
  refine priced 58 [(4,p 0x6cd62c6b1435892a49cc44f34518828c2),(2,p 0x366b16358a2641cc3cd24418820c2),(2,p 0x1b358b2239cc3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step15708 : Forces 14 118 10 [1,3,0,0,0,7,0,5,6,0,8,9,2] [] Required := by
  refine collision 7 9 11 13 11 ?_
  decide +kernel

theorem step7624 : Forces 14 118 9 [1,3,0,0,0,7,0,5,6,0,8,0,2] [] Required := by
  refine splitGap ?_ step15702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15703⟩, step15704⟩, step15705⟩, True.intro⟩, step15706⟩, True.intro⟩, True.intro⟩, step15707⟩, True.intro⟩, step15708⟩, True.intro⟩
  decide +kernel

theorem step15709 : Forces 14 118 10 [1,3,0,0,0,7,0,5,6,0,0,8,2] [9] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a49cc44f34518828c2),(2,p 0xdb6529229482641cc3cd24418820c2),(2,p 0x1b294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step15710 : Forces 14 118 10 [1,3,9,0,0,7,0,5,6,0,0,8,2] [] Required := by
  refine priced 1 [(1,p 0x2e52941ce7162108)] ?_
  decide +kernel

theorem step15711 : Forces 14 118 10 [1,3,0,9,0,7,0,5,6,0,0,8,2] [] Required := by
  refine priced 9997 [(379,p 0x6db35491aa41728e626414834618830c2),(113,p 0x6db35491aa41524e622414834618830c2),(38,p 0x6db2d4914a41324e61a314824418820c2),(644,p 0x6d7294914a41320e61a314824418820c2),(871,p 0x5ad6)] ?_
  decide +kernel

theorem step15712 : Forces 14 118 10 [1,3,0,0,9,7,0,5,6,0,0,8,2] [] Required := by
  refine priced 9998 [(56,p 0x6db35491aa41728e614729134618830c2),(281,p 0x6db35491aa41528e612729134618830c2),(112,p 0x6db354918a41524e612729134618830c2),(225,p 0x6db354918a41524e612728d34618830c2),(56,p 0x6db354918a41524e612728d34518828c2),(450,p 0x6ca52888e73091c318818c2),(224,p 0x5ad6)] ?_
  decide +kernel

theorem step15713 : Forces 14 118 10 [1,3,0,0,0,7,9,5,6,0,0,8,2] [] Required := by
  refine priced 10001 [(187,p 0x6db35491aa40c51c5a8c55344718838c2),(187,p 0x6db2d4914a40a51c528c4cd24418820c2),(654,p 0x1b6ca52452903cd24418820c2),(187,p 0x1b5ca52452903cd24418820c2),(280,p 0x3652943491c318818c2)] ?_
  decide +kernel

theorem step15714 : Forces 14 118 10 [1,3,0,0,0,7,0,5,6,9,0,8,2] [] Required := by
  refine priced 9998 [(664,p 0x6cd5a86ad235682e51cc4cf34618830c2),(41,p 0x6cd5a86ad235682a51cc3cd34518828c2),(166,p 0x1b2d6a2649cc34924418820c2),(208,p 0x16b5891c318818c2)] ?_
  decide +kernel

theorem step93724 : Forces 14 118 13 [1,3,0,0,0,7,0,5,6,0,9,8,2] [12] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step93725 : Forces 14 118 13 [1,3,12,0,0,7,0,5,6,0,9,8,2] [] Required := by
  refine priced 1 [(1,p 0x52941ce7162108)] ?_
  decide +kernel

theorem step136438 : Forces 14 118 14 [1,3,0,12,0,7,0,5,6,0,9,8,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step136439 : Forces 14 118 14 [1,3,13,12,0,7,0,5,6,0,9,8,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step136440 : Forces 14 118 14 [1,3,0,12,13,7,0,5,6,0,9,8,2] [] Required := by
  refine priced 5002 [(345,p 0xd9aa48d520a94730939441c834618830c2),(172,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step136441 : Forces 14 118 14 [1,3,0,12,0,7,13,5,6,0,9,8,2] [] Required := by
  refine priced 42 [(2,p 0xd9aa48d5205a8e294626494834618830c2),(3,p 0x2e529229481a294824418820c2)] ?_
  decide +kernel

theorem step136442 : Forces 14 118 14 [1,3,0,12,0,7,0,5,6,13,9,8,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step93726 : Forces 14 118 13 [1,3,0,12,0,7,0,5,6,0,9,8,2] [] Required := by
  refine splitGap ?_ step136438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136439⟩, True.intro⟩, step136440⟩, True.intro⟩, step136441⟩, True.intro⟩, True.intro⟩, step136442⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93727 : Forces 14 118 13 [1,3,0,0,12,7,0,5,6,0,9,8,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step93728 : Forces 14 118 13 [1,3,0,0,0,7,12,5,6,0,9,8,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step93729 : Forces 14 118 13 [1,3,0,0,0,7,0,5,6,12,9,8,2] [] Required := by
  refine priced 58 [(4,p 0x2a49cc44f34518828c2),(2,p 0x2641cc3cd24418820c2),(2,p 0x2239cc3491c318818c2)] ?_
  decide +kernel

theorem step54020 : Forces 14 118 12 [1,3,0,0,0,7,0,5,6,0,9,8,2] [] Required := by
  refine splitGap ?_ step93724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93725⟩, step93726⟩, step93727⟩, True.intro⟩, step93728⟩, True.intro⟩, True.intro⟩, step93729⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29287 : Forces 14 118 11 [1,3,0,0,0,7,0,5,6,0,9,8,2] [] Required := by
  refine advance 7 9 ?_ step54020
  decide +kernel

theorem step15715 : Forces 14 118 10 [1,3,0,0,0,7,0,5,6,0,9,8,2] [] Required := by
  refine advance 11 13 ?_ step29287
  decide +kernel

theorem step7625 : Forces 14 118 9 [1,3,0,0,0,7,0,5,6,0,0,8,2] [] Required := by
  refine splitGap ?_ step15709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15710⟩, step15711⟩, step15712⟩, True.intro⟩, step15713⟩, True.intro⟩, True.intro⟩, step15714⟩, step15715⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3259 : Forces 14 118 8 [1,3,0,0,0,7,0,5,6,0,0,0,2] [] Required := by
  refine splitGap ?_ step7618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7619⟩, step7620⟩, step7621⟩, True.intro⟩, step7622⟩, True.intro⟩, True.intro⟩, step7623⟩, step7624⟩, step7625⟩, True.intro⟩
  decide +kernel

theorem step3260 : Forces 14 118 8 [1,3,0,0,0,0,7,5,6,0,0,0,2] [] Required := by
  refine priced 10000 [(156,p 0x36db66a9235481aa3954d33c618830c2),(52,p 0x36db66a922d4816a3934d12c518828c2),(261,p 0x36db66a922d4816a3934cf2c518828c2),(52,p 0x36db65a922d4814a3934cf2c518828c2),(521,p 0x1b6d7294914a4113cb24418820c2),(520,p 0xdb6a94a48f2cb1c318818c2),(157,p 0x1b2d6b162108)] ?_
  decide +kernel

theorem step3261 : Forces 14 118 8 [1,3,0,0,0,0,0,5,6,7,0,0,2] [] Required := by
  refine priced 23 [(1,p 0x36d9ab50d5a46ad05d54cf34618830c2),(1,p 0x36d9ab50d5a45ad055544d2c518828c2)] ?_
  decide +kernel

theorem step7626 : Forces 14 118 9 [1,3,0,0,0,0,0,5,6,0,7,0,2] [8] Required := by
  refine priced 58 [(4,p 0x366b166cd5245a9055344f34518828c2),(2,p 0x366b166ca52452904d13cd24418820c2),(2,p 0x6cd62c529444f3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step7627 : Forces 14 118 9 [1,3,8,0,0,0,0,5,6,0,7,0,2] [] Required := by
  refine collision 1 3 7 9 11 ?_
  decide +kernel

theorem step7628 : Forces 14 118 9 [1,3,0,8,0,0,0,5,6,0,7,0,2] [] Required := by
  refine priced 9999 [(476,p 0x1b358b366a9235482e9a6414834618830c2),(95,p 0x1b358b366a922d482a9a239482c518828c2),(191,p 0x1b358b325a9229482689a314824418820c2),(381,p 0xd9ac59729492689a294824418820c2)] ?_
  decide +kernel

theorem step7629 : Forces 14 118 9 [1,3,0,0,8,0,0,5,6,0,7,0,2] [] Required := by
  refine priced 10001 [(370,p 0x1b358b366a9235482e992628f34618830c2),(371,p 0x1b358b366a922d482a992628f2c518828c2),(740,p 0x366b16294a2268c628b1c318818c2)] ?_
  decide +kernel

theorem step15716 : Forces 14 118 10 [1,3,0,0,0,8,0,5,6,0,7,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b366a922d482a49cc44f34518828c2),(2,p 0x1b358b36529229482641cc3cd24418820c2),(2,p 0x366b16294a2239cc3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step15717 : Forces 14 118 10 [1,3,9,0,0,8,0,5,6,0,7,0,2] [] Required := by
  refine priced 10000 [(490,p 0xd9ac59b35491aa41524e62678c41862083102),(588,p 0xd9ac5972d4914a41320e61a58841842082102),(491,p 0x1b358b14a5111ce61a2108),(196,p 0x6cd62c52941ce71a2108)] ?_
  decide +kernel

theorem step15718 : Forces 14 118 10 [1,3,0,9,0,8,0,5,6,0,7,0,2] [] Required := by
  refine priced 10003 [(321,p 0xd9ac59b35491aa41728e626414834618830c2),(149,p 0xd9ac59b354916a41524e626414834618830c2),(43,p 0xd9ac5972d4914a41324e61e314824418820c2),(641,p 0xd9ac5972d4914a41320e61a314824418820c2),(43,p 0x6cd62cb94a49320e61a314824418820c2)] ?_
  decide +kernel

theorem step15719 : Forces 14 118 10 [1,3,0,0,9,8,0,5,6,0,7,0,2] [] Required := by
  refine priced 10002 [(43,p 0xd9ac59b35491aa41728e612729134618830c2),(433,p 0xd9ac59b35491aa41728e612728f34618830c2),(217,p 0xd9ac59b354916a41324e612728f34618830c2),(43,p 0xd9ac59b2d4914a41324e612728f34618830c2),(390,p 0xd9ac58a52888e73091c318818c2)] ?_
  decide +kernel

theorem step15720 : Forces 14 118 10 [1,3,0,0,0,8,9,5,6,0,7,0,2] [] Required := by
  refine priced 10000 [(247,p 0xd9ac59b35491aa40c51c5a8c5533c718838c2),(864,p 0x366b166ca52452903cd24418820c2),(370,p 0x6cd62c52943491c318818c2)] ?_
  decide +kernel

theorem step15721 : Forces 14 118 10 [1,3,0,0,0,8,0,5,6,9,7,0,2] [] Required := by
  refine priced 58 [(4,p 0x6cd62c6b1435892a49cc44f34518828c2),(2,p 0x366b16358a2641cc3cd24418820c2),(2,p 0x1b358b2239cc3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step15722 : Forces 14 118 10 [1,3,0,0,0,8,0,5,6,0,7,9,2] [] Required := by
  refine collision 7 9 11 13 11 ?_
  decide +kernel

theorem step7630 : Forces 14 118 9 [1,3,0,0,0,8,0,5,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step15716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15717⟩, step15718⟩, step15719⟩, True.intro⟩, step15720⟩, True.intro⟩, True.intro⟩, step15721⟩, True.intro⟩, step15722⟩, True.intro⟩
  decide +kernel

theorem step7631 : Forces 14 118 9 [1,3,0,0,0,0,8,5,6,0,7,0,2] [] Required := by
  refine priced 16 [(1,p 0x1b358b366a922d4816a3934d12c518828c2),(1,p 0x6cd62cb94a4912cb24318818c2),(1,p 0x1b358b14a50f2cb1c318818c2)] ?_
  decide +kernel

theorem step7632 : Forces 14 118 9 [1,3,0,0,0,0,0,5,6,8,7,0,2] [] Required := by
  refine priced 58 [(4,p 0xd9ac58d6286b1255344f34518828c2),(2,p 0x6cd62c6b144d13cd24418820c2),(2,p 0x366b1644f3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step15723 : Forces 14 118 10 [1,3,0,0,0,0,0,5,6,0,7,8,2] [9] Required := by
  refine priced 58 [(4,p 0x6cd5245a9055344f34518828c2),(2,p 0x6ca52452904d13cd24418820c2),(2,p 0x529444f3491c318818c2)] ?_
  decide +kernel

theorem step15724 : Forces 14 118 10 [1,3,9,0,0,0,0,5,6,0,7,8,2] [] Required := by
  refine priced 1 [(1,p 0x52941ce7162108)] ?_
  decide +kernel

theorem step93730 : Forces 14 118 13 [1,3,0,9,0,0,0,5,6,0,7,8,2] [12] Required := by
  refine priced 58 [(4,p 0x366a922d482a9a2394834518828c2),(2,p 0x36529229482689e314824418820c2),(2,p 0xa52889e314a1c318818c2)] ?_
  decide +kernel

theorem step93731 : Forces 14 118 13 [1,3,12,9,0,0,0,5,6,0,7,8,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step136443 : Forces 14 118 14 [1,3,0,9,12,0,0,5,6,0,7,8,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a4154c8314398834518828c2),(2,p 0x1b294914a413447314318824418820c2),(2,p 0xa52889e318a1c318818c2)] ?_
  decide +kernel

theorem step136444 : Forces 14 118 14 [1,3,13,9,12,0,0,5,6,0,7,8,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step162873 : Forces 14 118 15 [1,3,0,9,12,13,0,5,6,0,7,8,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step162874 : Forces 14 118 15 [1,3,14,9,12,13,0,5,6,0,7,8,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step162875 : Forces 14 118 15 [1,3,0,9,12,13,14,5,6,0,7,8,2] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step162876 : Forces 14 118 15 [1,3,0,9,12,13,0,5,6,14,7,8,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step136445 : Forces 14 118 14 [1,3,0,9,12,13,0,5,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step162873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162874⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162875⟩, True.intro⟩, True.intro⟩, step162876⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136446 : Forces 14 118 14 [1,3,0,9,12,0,13,5,6,0,7,8,2] [] Required := by
  refine priced 10004 [(667,p 0xd9aa48d520528e4c831439882c518828c2),(1333,p 0xa528318c1c318818c2)] ?_
  decide +kernel

theorem step136447 : Forces 14 118 14 [1,3,0,9,12,0,0,5,6,13,7,8,2] [] Required := by
  refine priced 58 [(4,p 0x154c8314398834518828c2),(2,p 0x13447314318824418820c2),(2,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step93732 : Forces 14 118 13 [1,3,0,9,12,0,0,5,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step136443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136444⟩, True.intro⟩, True.intro⟩, step136445⟩, step136446⟩, True.intro⟩, True.intro⟩, step136447⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136448 : Forces 14 118 14 [1,3,0,9,0,12,0,5,6,0,7,8,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step136449 : Forces 14 118 14 [1,3,13,9,0,12,0,5,6,0,7,8,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step162877 : Forces 14 118 15 [1,3,0,9,13,12,0,5,6,0,7,8,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step162878 : Forces 14 118 15 [1,3,14,9,13,12,0,5,6,0,7,8,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step162879 : Forces 14 118 15 [1,3,0,9,13,12,14,5,6,0,7,8,2] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step162880 : Forces 14 118 15 [1,3,0,9,13,12,0,5,6,14,7,8,2] [] Required := by
  refine collision 4 6 7 10 25 ?_
  decide +kernel

theorem step136450 : Forces 14 118 14 [1,3,0,9,13,12,0,5,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step162877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162878⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162879⟩, True.intro⟩, True.intro⟩, step162880⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162881 : Forces 14 118 15 [1,3,0,9,0,12,13,5,6,0,7,8,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step162882 : Forces 14 118 15 [1,3,14,9,0,12,13,5,6,0,7,8,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step181279 : Forces 14 118 17 [1,3,0,9,14,12,13,5,6,0,7,8,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181280 : Forces 14 118 17 [1,3,16,9,14,12,13,5,6,0,7,8,2] [] Required := by
  refine collision 2 4 5 7 25 ?_
  decide +kernel

theorem step181281 : Forces 14 118 17 [1,3,0,9,14,12,13,5,6,16,7,8,2] [] Required := by
  refine collision 3 5 9 11 23 ?_
  decide +kernel

theorem step174548 : Forces 14 118 16 [1,3,0,9,14,12,13,5,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step181279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181280⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181281⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162883 : Forces 14 118 15 [1,3,0,9,14,12,13,5,6,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step174548
  decide +kernel

theorem step162884 : Forces 14 118 15 [1,3,0,9,0,12,13,5,6,14,7,8,2] [] Required := by
  refine collision 5 7 7 10 25 ?_
  decide +kernel

theorem step136451 : Forces 14 118 14 [1,3,0,9,0,12,13,5,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step162881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162882⟩, True.intro⟩, step162883⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162884⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136452 : Forces 14 118 14 [1,3,0,9,0,12,0,5,6,13,7,8,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step93733 : Forces 14 118 13 [1,3,0,9,0,12,0,5,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step136448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136449⟩, True.intro⟩, step136450⟩, True.intro⟩, step136451⟩, True.intro⟩, True.intro⟩, step136452⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93734 : Forces 14 118 13 [1,3,0,9,0,0,12,5,6,0,7,8,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step93735 : Forces 14 118 13 [1,3,0,9,0,0,0,5,6,12,7,8,2] [] Required := by
  refine priced 58 [(4,p 0x2a9a2394834518828c2),(2,p 0x2689e314824418820c2),(2,p 0x89e314a1c318818c2)] ?_
  decide +kernel

theorem step54021 : Forces 14 118 12 [1,3,0,9,0,0,0,5,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step93730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93731⟩, True.intro⟩, step93732⟩, step93733⟩, step93734⟩, True.intro⟩, True.intro⟩, step93735⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29288 : Forces 14 118 11 [1,3,0,9,0,0,0,5,6,0,7,8,2] [] Required := by
  refine advance 7 9 ?_ step54021
  decide +kernel

theorem step15725 : Forces 14 118 10 [1,3,0,9,0,0,0,5,6,0,7,8,2] [] Required := by
  refine advance 11 13 ?_ step29288
  decide +kernel

theorem step15726 : Forces 14 118 10 [1,3,0,0,9,0,0,5,6,0,7,8,2] [] Required := by
  refine priced 10002 [(417,p 0x366a9235482e992629134618830c2),(208,p 0x366a9235482e992628f2c518828c2),(104,p 0x1729492268c628b1c318818c2),(938,p 0x294a2268c628b1c318818c2)] ?_
  decide +kernel

theorem step93736 : Forces 14 118 13 [1,3,0,0,0,9,0,5,6,0,7,8,2] [12] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step93737 : Forces 14 118 13 [1,3,12,0,0,9,0,5,6,0,7,8,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step136453 : Forces 14 118 14 [1,3,0,12,0,9,0,5,6,0,7,8,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step136454 : Forces 14 118 14 [1,3,13,12,0,9,0,5,6,0,7,8,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step162885 : Forces 14 118 15 [1,3,0,12,13,9,0,5,6,0,7,8,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step162886 : Forces 14 118 15 [1,3,14,12,13,9,0,5,6,0,7,8,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step162887 : Forces 14 118 15 [1,3,0,12,13,9,14,5,6,0,7,8,2] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step162888 : Forces 14 118 15 [1,3,0,12,13,9,0,5,6,14,7,8,2] [] Required := by
  refine collision 3 5 7 10 25 ?_
  decide +kernel

theorem step136455 : Forces 14 118 14 [1,3,0,12,13,9,0,5,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step162885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162886⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162887⟩, True.intro⟩, True.intro⟩, step162888⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162889 : Forces 14 118 15 [1,3,0,12,0,9,13,5,6,0,7,8,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step162890 : Forces 14 118 15 [1,3,14,12,0,9,13,5,6,0,7,8,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step181282 : Forces 14 118 17 [1,3,0,12,14,9,13,5,6,0,7,8,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step186853 : Forces 14 118 22 [1,3,16,12,14,9,13,5,6,0,7,8,2] [21] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e),(2,p 0x6ca5245290),(2,p 0x5294)] ?_
  decide +kernel

theorem step186854 : Forces 14 118 22 [1,3,16,12,14,9,13,5,6,21,7,8,2] [] Required := by
  refine collision 4 7 9 12 36 ?_
  decide +kernel

theorem step186842 : Forces 14 118 21 [1,3,16,12,14,9,13,5,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step186853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186854⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186781 : Forces 14 118 20 [1,3,16,12,14,9,13,5,6,0,7,8,2] [] Required := by
  refine advance 0 3 ?_ step186842
  decide +kernel

theorem step186482 : Forces 14 118 19 [1,3,16,12,14,9,13,5,6,0,7,8,2] [] Required := by
  refine advance 1 3 ?_ step186781
  decide +kernel

theorem step185150 : Forces 14 118 18 [1,3,16,12,14,9,13,5,6,0,7,8,2] [] Required := by
  refine advance 6 8 ?_ step186482
  decide +kernel

theorem step181283 : Forces 14 118 17 [1,3,16,12,14,9,13,5,6,0,7,8,2] [] Required := by
  refine advance 10 13 ?_ step185150
  decide +kernel

theorem step181284 : Forces 14 118 17 [1,3,0,12,14,9,13,5,6,16,7,8,2] [] Required := by
  refine collision 5 9 9 13 33 ?_
  decide +kernel

theorem step174549 : Forces 14 118 16 [1,3,0,12,14,9,13,5,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step181282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181283⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181284⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162891 : Forces 14 118 15 [1,3,0,12,14,9,13,5,6,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step174549
  decide +kernel

theorem step162892 : Forces 14 118 15 [1,3,0,12,0,9,13,5,6,14,7,8,2] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step136456 : Forces 14 118 14 [1,3,0,12,0,9,13,5,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step162889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162890⟩, True.intro⟩, step162891⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162892⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136457 : Forces 14 118 14 [1,3,0,12,0,9,0,5,6,13,7,8,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step93738 : Forces 14 118 13 [1,3,0,12,0,9,0,5,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step136453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136454⟩, True.intro⟩, step136455⟩, True.intro⟩, step136456⟩, True.intro⟩, True.intro⟩, step136457⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136458 : Forces 14 118 14 [1,3,0,0,12,9,0,5,6,0,7,8,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step136459 : Forces 14 118 14 [1,3,13,0,12,9,0,5,6,0,7,8,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step162893 : Forces 14 118 15 [1,3,0,13,12,9,0,5,6,0,7,8,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step162894 : Forces 14 118 15 [1,3,14,13,12,9,0,5,6,0,7,8,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step162895 : Forces 14 118 15 [1,3,0,13,12,9,14,5,6,0,7,8,2] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step162896 : Forces 14 118 15 [1,3,0,13,12,9,0,5,6,14,7,8,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step136460 : Forces 14 118 14 [1,3,0,13,12,9,0,5,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step162893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162894⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162895⟩, True.intro⟩, True.intro⟩, step162896⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136461 : Forces 14 118 14 [1,3,0,0,12,9,13,5,6,0,7,8,2] [] Required := by
  refine priced 9997 [(571,p 0x6cd5246a902d4714a31134518828c2),(1429,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step136462 : Forces 14 118 14 [1,3,0,0,12,9,0,5,6,13,7,8,2] [] Required := by
  refine priced 58 [(4,p 0x1524e610728f34518828c2),(2,p 0x1320e60e728d24418820c2),(2,p 0x88e73091c318818c2)] ?_
  decide +kernel

theorem step93739 : Forces 14 118 13 [1,3,0,0,12,9,0,5,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step136458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136459⟩, step136460⟩, True.intro⟩, True.intro⟩, step136461⟩, True.intro⟩, True.intro⟩, step136462⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step93740 : Forces 14 118 13 [1,3,0,0,0,9,12,5,6,0,7,8,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step93741 : Forces 14 118 13 [1,3,0,0,0,9,0,5,6,12,7,8,2] [] Required := by
  refine priced 58 [(4,p 0x2a49cc44f34518828c2),(2,p 0x2641cc3cd24418820c2),(2,p 0x2239cc3491c318818c2)] ?_
  decide +kernel

theorem step54022 : Forces 14 118 12 [1,3,0,0,0,9,0,5,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step93736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step93737⟩, step93738⟩, step93739⟩, True.intro⟩, step93740⟩, True.intro⟩, True.intro⟩, step93741⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step29289 : Forces 14 118 11 [1,3,0,0,0,9,0,5,6,0,7,8,2] [] Required := by
  refine advance 7 9 ?_ step54022
  decide +kernel

theorem step15727 : Forces 14 118 10 [1,3,0,0,0,9,0,5,6,0,7,8,2] [] Required := by
  refine advance 11 13 ?_ step29289
  decide +kernel

theorem step15728 : Forces 14 118 10 [1,3,0,0,0,0,9,5,6,0,7,8,2] [] Required := by
  refine priced 9999 [(476,p 0x366a9235481aa3954d12c518828c2),(476,p 0x14a50f3491c318818c2),(1429,p 0x14a50f2c91c318818c2),(2857,p 0x2108)] ?_
  decide +kernel

theorem step15729 : Forces 14 118 10 [1,3,0,0,0,0,0,5,6,9,7,8,2] [] Required := by
  refine collision 8 10 10 12 15 ?_
  decide +kernel

theorem step7633 : Forces 14 118 9 [1,3,0,0,0,0,0,5,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step15723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step15724⟩, step15725⟩, step15726⟩, step15727⟩, step15728⟩, True.intro⟩, True.intro⟩, step15729⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3262 : Forces 14 118 8 [1,3,0,0,0,0,0,5,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step7626 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7627⟩, step7628⟩, step7629⟩, step7630⟩, step7631⟩, True.intro⟩, True.intro⟩, step7632⟩, True.intro⟩, step7633⟩, True.intro⟩
  decide +kernel

end Pure14L118
