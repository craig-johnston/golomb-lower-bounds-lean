import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7889 : Forces 14 118 9 [1,3,0,0,0,0,0,6,5,0,7,0,2] [8] Required := by
  refine priced 58 [(4,p 0x366b166cd5245a9055344f34518828c2),(2,p 0x366b166ca52452904d13cd24418820c2),(2,p 0x6cd62c529444f3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step7890 : Forces 14 118 9 [1,3,8,0,0,0,0,6,5,0,7,0,2] [] Required := by
  refine collision 1 3 7 9 11 ?_
  decide +kernel

theorem step7891 : Forces 14 118 9 [1,3,0,8,0,0,0,6,5,0,7,0,2] [] Required := by
  refine priced 10001 [(494,p 0x1b358b366a9235482e9a6414834618830c2),(123,p 0x1b358b366a922d482a99e31482c518828c2),(124,p 0x1b358b2e5a9229482699a314824418820c2),(370,p 0xd9ac59729492689a294824418820c2)] ?_
  decide +kernel

theorem step7892 : Forces 14 118 9 [1,3,0,0,8,0,0,6,5,0,7,0,2] [] Required := by
  refine priced 10001 [(370,p 0x1b358b366a9235482e992628f34618830c2),(371,p 0x1b358b366a922d482a992628f2c518828c2),(740,p 0x366b16294a2268c628b1c318818c2)] ?_
  decide +kernel

theorem step16228 : Forces 14 118 10 [1,3,0,0,0,8,0,6,5,0,7,0,2] [9] Required := by
  refine priced 58 [(4,p 0x1b358b366a922d482a49cc44f34518828c2),(2,p 0x1b358b36529229482641cc3cd24418820c2),(2,p 0x366b16294a2239cc3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step16229 : Forces 14 118 10 [1,3,9,0,0,8,0,6,5,0,7,0,2] [] Required := by
  refine priced 10000 [(490,p 0xd9ac59b35491aa41524e62678c41862083102),(588,p 0xd9ac5972d4914a41320e61a58841842082102),(491,p 0x1b358b14a5111ce61a2108),(196,p 0x6cd62c52941ce71a2108)] ?_
  decide +kernel

theorem step16230 : Forces 14 118 10 [1,3,0,9,0,8,0,6,5,0,7,0,2] [] Required := by
  refine priced 42 [(1,p 0xd9ac59b35491aa41728e626414834618830c2),(1,p 0xd9ac59b35491aa41724e626414834618830c2),(1,p 0xd9ac59b2d4914a41320e61a314824418820c2),(2,p 0x6cd62cb94a49320e61a314824418820c2)] ?_
  decide +kernel

theorem step16231 : Forces 14 118 10 [1,3,0,0,9,8,0,6,5,0,7,0,2] [] Required := by
  refine priced 10003 [(741,p 0xd9ac59b35491aa41524e612728f34618830c2),(370,p 0xd9ac58a52888e73091c318818c2)] ?_
  decide +kernel

theorem step16232 : Forces 14 118 10 [1,3,0,0,0,8,9,6,5,0,7,0,2] [] Required := by
  refine priced 10000 [(247,p 0xd9ac59b35491aa40c51c5a8c5533c718838c2),(864,p 0x366b166ca52452903cd24418820c2),(370,p 0x6cd62c52943491c318818c2)] ?_
  decide +kernel

theorem step16233 : Forces 14 118 10 [1,3,0,0,0,8,0,6,5,9,7,0,2] [] Required := by
  refine priced 58 [(4,p 0x6cd62c6b1435892a49cc44f34518828c2),(2,p 0x366b16358a2641cc3cd24418820c2),(2,p 0x1b358b2239cc3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step16234 : Forces 14 118 10 [1,3,0,0,0,8,0,6,5,0,7,9,2] [] Required := by
  refine collision 7 9 11 13 11 ?_
  decide +kernel

theorem step7893 : Forces 14 118 9 [1,3,0,0,0,8,0,6,5,0,7,0,2] [] Required := by
  refine splitGap ?_ step16228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16229⟩, step16230⟩, step16231⟩, True.intro⟩, step16232⟩, True.intro⟩, True.intro⟩, step16233⟩, True.intro⟩, step16234⟩, True.intro⟩
  decide +kernel

theorem step7894 : Forces 14 118 9 [1,3,0,0,0,0,8,6,5,0,7,0,2] [] Required := by
  refine priced 16 [(1,p 0x1b358b366a922d4816a3934d12c518828c2),(1,p 0x6cd62cb94a4912cb24318818c2),(1,p 0x1b358b14a50f2cb1c318818c2)] ?_
  decide +kernel

theorem step7895 : Forces 14 118 9 [1,3,0,0,0,0,0,6,5,8,7,0,2] [] Required := by
  refine priced 58 [(4,p 0xd9ac58d6286b1255344f34518828c2),(2,p 0x6cd62c6b144d13cd24418820c2),(2,p 0x366b1644f3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step16235 : Forces 14 118 10 [1,3,0,0,0,0,0,6,5,0,7,8,2] [9] Required := by
  refine priced 58 [(4,p 0x6cd5245a9055344f34518828c2),(2,p 0x6ca52452904d13cd24418820c2),(2,p 0x529444f3491c318818c2)] ?_
  decide +kernel

theorem step16236 : Forces 14 118 10 [1,3,9,0,0,0,0,6,5,0,7,8,2] [] Required := by
  refine priced 1 [(1,p 0x52941ce7162108)] ?_
  decide +kernel

theorem step95498 : Forces 14 118 13 [1,3,0,9,0,0,0,6,5,0,7,8,2] [12] Required := by
  refine priced 58 [(4,p 0x366a922d482a9a2394834518828c2),(2,p 0x36529229482689e314824418820c2),(2,p 0xa52889e314a1c318818c2)] ?_
  decide +kernel

theorem step95499 : Forces 14 118 13 [1,3,12,9,0,0,0,6,5,0,7,8,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step137583 : Forces 14 118 14 [1,3,0,9,12,0,0,6,5,0,7,8,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a4154c8314398834518828c2),(2,p 0x1b294914a413447314318824418820c2),(2,p 0xa52889e318a1c318818c2)] ?_
  decide +kernel

theorem step137584 : Forces 14 118 14 [1,3,13,9,12,0,0,6,5,0,7,8,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step163589 : Forces 14 118 15 [1,3,0,9,12,13,0,6,5,0,7,8,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step163590 : Forces 14 118 15 [1,3,14,9,12,13,0,6,5,0,7,8,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step163591 : Forces 14 118 15 [1,3,0,9,12,13,14,6,5,0,7,8,2] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step163592 : Forces 14 118 15 [1,3,0,9,12,13,0,6,5,14,7,8,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step137585 : Forces 14 118 14 [1,3,0,9,12,13,0,6,5,0,7,8,2] [] Required := by
  refine splitGap ?_ step163589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163590⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163591⟩, True.intro⟩, True.intro⟩, step163592⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163593 : Forces 14 118 15 [1,3,0,9,12,0,13,6,5,0,7,8,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step163594 : Forces 14 118 15 [1,3,14,9,12,0,13,6,5,0,7,8,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step181462 : Forces 14 118 17 [1,3,0,9,12,14,13,6,5,0,7,8,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181463 : Forces 14 118 17 [1,3,16,9,12,14,13,6,5,0,7,8,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step181464 : Forces 14 118 17 [1,3,0,9,12,14,13,6,5,16,7,8,2] [] Required := by
  refine collision 5 8 9 13 33 ?_
  decide +kernel

theorem step174830 : Forces 14 118 16 [1,3,0,9,12,14,13,6,5,0,7,8,2] [] Required := by
  refine splitGap ?_ step181462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181463⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181464⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163595 : Forces 14 118 15 [1,3,0,9,12,14,13,6,5,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step174830
  decide +kernel

theorem step163596 : Forces 14 118 15 [1,3,0,9,12,0,13,6,5,14,7,8,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step137586 : Forces 14 118 14 [1,3,0,9,12,0,13,6,5,0,7,8,2] [] Required := by
  refine splitGap ?_ step163593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163594⟩, True.intro⟩, True.intro⟩, step163595⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163596⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137587 : Forces 14 118 14 [1,3,0,9,12,0,0,6,5,13,7,8,2] [] Required := by
  refine priced 58 [(4,p 0x154c8314398834518828c2),(2,p 0x13447314318824418820c2),(2,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step95500 : Forces 14 118 13 [1,3,0,9,12,0,0,6,5,0,7,8,2] [] Required := by
  refine splitGap ?_ step137583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137584⟩, True.intro⟩, True.intro⟩, step137585⟩, step137586⟩, True.intro⟩, True.intro⟩, step137587⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137588 : Forces 14 118 14 [1,3,0,9,0,12,0,6,5,0,7,8,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step137589 : Forces 14 118 14 [1,3,13,9,0,12,0,6,5,0,7,8,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step163597 : Forces 14 118 15 [1,3,0,9,13,12,0,6,5,0,7,8,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step163598 : Forces 14 118 15 [1,3,14,9,13,12,0,6,5,0,7,8,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step163599 : Forces 14 118 15 [1,3,0,9,13,12,14,6,5,0,7,8,2] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step163600 : Forces 14 118 15 [1,3,0,9,13,12,0,6,5,14,7,8,2] [] Required := by
  refine collision 3 6 8 12 34 ?_
  decide +kernel

theorem step137590 : Forces 14 118 14 [1,3,0,9,13,12,0,6,5,0,7,8,2] [] Required := by
  refine splitGap ?_ step163597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163598⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163599⟩, True.intro⟩, True.intro⟩, step163600⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163601 : Forces 14 118 15 [1,3,0,9,0,12,13,6,5,0,7,8,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step163602 : Forces 14 118 15 [1,3,14,9,0,12,13,6,5,0,7,8,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step181465 : Forces 14 118 17 [1,3,0,9,14,12,13,6,5,0,7,8,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181466 : Forces 14 118 17 [1,3,16,9,14,12,13,6,5,0,7,8,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step181467 : Forces 14 118 17 [1,3,0,9,14,12,13,6,5,16,7,8,2] [] Required := by
  refine collision 5 8 9 12 31 ?_
  decide +kernel

theorem step174831 : Forces 14 118 16 [1,3,0,9,14,12,13,6,5,0,7,8,2] [] Required := by
  refine splitGap ?_ step181465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181466⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181467⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163603 : Forces 14 118 15 [1,3,0,9,14,12,13,6,5,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step174831
  decide +kernel

theorem step163604 : Forces 14 118 15 [1,3,0,9,0,12,13,6,5,14,7,8,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step137591 : Forces 14 118 14 [1,3,0,9,0,12,13,6,5,0,7,8,2] [] Required := by
  refine splitGap ?_ step163601 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163602⟩, True.intro⟩, step163603⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163604⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137592 : Forces 14 118 14 [1,3,0,9,0,12,0,6,5,13,7,8,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step95501 : Forces 14 118 13 [1,3,0,9,0,12,0,6,5,0,7,8,2] [] Required := by
  refine splitGap ?_ step137588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137589⟩, True.intro⟩, step137590⟩, True.intro⟩, step137591⟩, True.intro⟩, True.intro⟩, step137592⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137593 : Forces 14 118 14 [1,3,0,9,0,0,12,6,5,0,7,8,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step137594 : Forces 14 118 14 [1,3,13,9,0,0,12,6,5,0,7,8,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step163605 : Forces 14 118 15 [1,3,0,9,13,0,12,6,5,0,7,8,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step163606 : Forces 14 118 15 [1,3,14,9,13,0,12,6,5,0,7,8,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step181468 : Forces 14 118 17 [1,3,0,9,13,14,12,6,5,0,7,8,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step186855 : Forces 14 118 22 [1,3,16,9,13,14,12,6,5,0,7,8,2] [21] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e),(2,p 0x6ca5245290),(2,p 0x5294)] ?_
  decide +kernel

theorem step186856 : Forces 14 118 22 [1,3,16,9,13,14,12,6,5,21,7,8,2] [] Required := by
  refine collision 2 5 9 13 38 ?_
  decide +kernel

theorem step186843 : Forces 14 118 21 [1,3,16,9,13,14,12,6,5,0,7,8,2] [] Required := by
  refine splitGap ?_ step186855 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186856⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186782 : Forces 14 118 20 [1,3,16,9,13,14,12,6,5,0,7,8,2] [] Required := by
  refine advance 0 3 ?_ step186843
  decide +kernel

theorem step186504 : Forces 14 118 19 [1,3,16,9,13,14,12,6,5,0,7,8,2] [] Required := by
  refine advance 1 3 ?_ step186782
  decide +kernel

theorem step185206 : Forces 14 118 18 [1,3,16,9,13,14,12,6,5,0,7,8,2] [] Required := by
  refine advance 6 8 ?_ step186504
  decide +kernel

theorem step181469 : Forces 14 118 17 [1,3,16,9,13,14,12,6,5,0,7,8,2] [] Required := by
  refine advance 10 13 ?_ step185206
  decide +kernel

theorem step181470 : Forces 14 118 17 [1,3,0,9,13,14,12,6,5,16,7,8,2] [] Required := by
  refine collision 6 9 9 11 23 ?_
  decide +kernel

theorem step174832 : Forces 14 118 16 [1,3,0,9,13,14,12,6,5,0,7,8,2] [] Required := by
  refine splitGap ?_ step181468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181469⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181470⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163607 : Forces 14 118 15 [1,3,0,9,13,14,12,6,5,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step174832
  decide +kernel

theorem step163608 : Forces 14 118 15 [1,3,0,9,13,0,12,6,5,14,7,8,2] [] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step137595 : Forces 14 118 14 [1,3,0,9,13,0,12,6,5,0,7,8,2] [] Required := by
  refine splitGap ?_ step163605 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163606⟩, True.intro⟩, True.intro⟩, step163607⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163608⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163609 : Forces 14 118 15 [1,3,0,9,0,13,12,6,5,0,7,8,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step163610 : Forces 14 118 15 [1,3,14,9,0,13,12,6,5,0,7,8,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step163611 : Forces 14 118 15 [1,3,0,9,14,13,12,6,5,0,7,8,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step163612 : Forces 14 118 15 [1,3,0,9,0,13,12,6,5,14,7,8,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step137596 : Forces 14 118 14 [1,3,0,9,0,13,12,6,5,0,7,8,2] [] Required := by
  refine splitGap ?_ step163609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163610⟩, True.intro⟩, step163611⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163612⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137597 : Forces 14 118 14 [1,3,0,9,0,0,12,6,5,13,7,8,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step95502 : Forces 14 118 13 [1,3,0,9,0,0,12,6,5,0,7,8,2] [] Required := by
  refine splitGap ?_ step137593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137594⟩, True.intro⟩, step137595⟩, step137596⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137597⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95503 : Forces 14 118 13 [1,3,0,9,0,0,0,6,5,12,7,8,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step55409 : Forces 14 118 12 [1,3,0,9,0,0,0,6,5,0,7,8,2] [] Required := by
  refine splitGap ?_ step95498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95499⟩, True.intro⟩, step95500⟩, step95501⟩, step95502⟩, True.intro⟩, True.intro⟩, step95503⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30001 : Forces 14 118 11 [1,3,0,9,0,0,0,6,5,0,7,8,2] [] Required := by
  refine advance 7 9 ?_ step55409
  decide +kernel

theorem step16237 : Forces 14 118 10 [1,3,0,9,0,0,0,6,5,0,7,8,2] [] Required := by
  refine advance 11 13 ?_ step30001
  decide +kernel

theorem step16238 : Forces 14 118 10 [1,3,0,0,9,0,0,6,5,0,7,8,2] [] Required := by
  refine priced 9998 [(385,p 0x366a9235482a992628f34518828c2),(384,p 0x366a922d482a992628f34518828c2),(769,p 0x294a2268c628b1c318818c2)] ?_
  decide +kernel

theorem step95504 : Forces 14 118 13 [1,3,0,0,0,9,0,6,5,0,7,8,2] [12] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step95505 : Forces 14 118 13 [1,3,12,0,0,9,0,6,5,0,7,8,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step137598 : Forces 14 118 14 [1,3,0,12,0,9,0,6,5,0,7,8,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step137599 : Forces 14 118 14 [1,3,13,12,0,9,0,6,5,0,7,8,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step163613 : Forces 14 118 15 [1,3,0,12,13,9,0,6,5,0,7,8,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step163614 : Forces 14 118 15 [1,3,14,12,13,9,0,6,5,0,7,8,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step163615 : Forces 14 118 15 [1,3,0,12,13,9,14,6,5,0,7,8,2] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step163616 : Forces 14 118 15 [1,3,0,12,13,9,0,6,5,14,7,8,2] [] Required := by
  refine collision 3 6 8 12 34 ?_
  decide +kernel

theorem step137600 : Forces 14 118 14 [1,3,0,12,13,9,0,6,5,0,7,8,2] [] Required := by
  refine splitGap ?_ step163613 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163614⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163615⟩, True.intro⟩, True.intro⟩, step163616⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163617 : Forces 14 118 15 [1,3,0,12,0,9,13,6,5,0,7,8,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step163618 : Forces 14 118 15 [1,3,14,12,0,9,13,6,5,0,7,8,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step181471 : Forces 14 118 17 [1,3,0,12,14,9,13,6,5,0,7,8,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181472 : Forces 14 118 17 [1,3,16,12,14,9,13,6,5,0,7,8,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step181473 : Forces 14 118 17 [1,3,0,12,14,9,13,6,5,16,7,8,2] [] Required := by
  refine collision 5 9 9 13 33 ?_
  decide +kernel

theorem step174833 : Forces 14 118 16 [1,3,0,12,14,9,13,6,5,0,7,8,2] [] Required := by
  refine splitGap ?_ step181471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181472⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181473⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163619 : Forces 14 118 15 [1,3,0,12,14,9,13,6,5,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step174833
  decide +kernel

theorem step163620 : Forces 14 118 15 [1,3,0,12,0,9,13,6,5,14,7,8,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step137601 : Forces 14 118 14 [1,3,0,12,0,9,13,6,5,0,7,8,2] [] Required := by
  refine splitGap ?_ step163617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163618⟩, True.intro⟩, step163619⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163620⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137602 : Forces 14 118 14 [1,3,0,12,0,9,0,6,5,13,7,8,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step95506 : Forces 14 118 13 [1,3,0,12,0,9,0,6,5,0,7,8,2] [] Required := by
  refine splitGap ?_ step137598 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137599⟩, True.intro⟩, step137600⟩, True.intro⟩, step137601⟩, True.intro⟩, True.intro⟩, step137602⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137603 : Forces 14 118 14 [1,3,0,0,12,9,0,6,5,0,7,8,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step137604 : Forces 14 118 14 [1,3,13,0,12,9,0,6,5,0,7,8,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step163621 : Forces 14 118 15 [1,3,0,13,12,9,0,6,5,0,7,8,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step163622 : Forces 14 118 15 [1,3,14,13,12,9,0,6,5,0,7,8,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step163623 : Forces 14 118 15 [1,3,0,13,12,9,14,6,5,0,7,8,2] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step163624 : Forces 14 118 15 [1,3,0,13,12,9,0,6,5,14,7,8,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step137605 : Forces 14 118 14 [1,3,0,13,12,9,0,6,5,0,7,8,2] [] Required := by
  refine splitGap ?_ step163621 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163622⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163623⟩, True.intro⟩, True.intro⟩, step163624⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step137606 : Forces 14 118 14 [1,3,0,0,12,9,13,6,5,0,7,8,2] [] Required := by
  refine priced 9997 [(571,p 0x6cd5246a902d4714a31134518828c2),(1429,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step137607 : Forces 14 118 14 [1,3,0,0,12,9,0,6,5,13,7,8,2] [] Required := by
  refine priced 58 [(4,p 0x1524e610728f34518828c2),(2,p 0x1320e60e728d24418820c2),(2,p 0x88e73091c318818c2)] ?_
  decide +kernel

theorem step95507 : Forces 14 118 13 [1,3,0,0,12,9,0,6,5,0,7,8,2] [] Required := by
  refine splitGap ?_ step137603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137604⟩, step137605⟩, True.intro⟩, True.intro⟩, step137606⟩, True.intro⟩, True.intro⟩, step137607⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95508 : Forces 14 118 13 [1,3,0,0,0,9,12,6,5,0,7,8,2] [] Required := by
  refine priced 9997 [(526,p 0x1b35491aa40b51c528c4d134518828c2),(527,p 0x2a52923491c318818c2),(1052,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step95509 : Forces 14 118 13 [1,3,0,0,0,9,0,6,5,12,7,8,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step55410 : Forces 14 118 12 [1,3,0,0,0,9,0,6,5,0,7,8,2] [] Required := by
  refine splitGap ?_ step95504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95505⟩, step95506⟩, step95507⟩, True.intro⟩, step95508⟩, True.intro⟩, True.intro⟩, step95509⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30002 : Forces 14 118 11 [1,3,0,0,0,9,0,6,5,0,7,8,2] [] Required := by
  refine advance 7 9 ?_ step55410
  decide +kernel

theorem step16239 : Forces 14 118 10 [1,3,0,0,0,9,0,6,5,0,7,8,2] [] Required := by
  refine advance 11 13 ?_ step30002
  decide +kernel

theorem step16240 : Forces 14 118 10 [1,3,0,0,0,0,9,6,5,0,7,8,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step16241 : Forces 14 118 10 [1,3,0,0,0,0,0,6,5,9,7,8,2] [] Required := by
  refine priced 58 [(4,p 0x55344f34518828c2),(2,p 0x4d13cd24418820c2),(2,p 0x44f3491c318818c2)] ?_
  decide +kernel

theorem step7896 : Forces 14 118 9 [1,3,0,0,0,0,0,6,5,0,7,8,2] [] Required := by
  refine splitGap ?_ step16235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step16236⟩, step16237⟩, step16238⟩, step16239⟩, step16240⟩, True.intro⟩, True.intro⟩, step16241⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3334 : Forces 14 118 8 [1,3,0,0,0,0,0,6,5,0,7,0,2] [] Required := by
  refine splitGap ?_ step7889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7890⟩, step7891⟩, step7892⟩, step7893⟩, step7894⟩, True.intro⟩, True.intro⟩, step7895⟩, True.intro⟩, step7896⟩, True.intro⟩
  decide +kernel

end Pure14L118
