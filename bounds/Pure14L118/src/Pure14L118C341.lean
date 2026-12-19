import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step30331 : Forces 14 118 11 [1,3,0,0,0,0,7,0,5,0,9,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524b94839344f34518828c2),(2,p 0x6ca524a9283913cd24418820c2),(2,p 0xa528990838f3491c318818c2)] ?_
  decide +kernel

theorem step30332 : Forces 14 118 11 [1,3,10,0,0,0,7,0,5,0,9,6,2] [] Required := by
  refine priced 25 [(3,p 0x325a924c941c79e58841842082102),(1,p 0x2e52924c941c79a58841842082102),(2,p 0x2a52924c841c7962108),(3,p 0x14a5084207962108)] ?_
  decide +kernel

theorem step56013 : Forces 14 118 12 [1,3,0,10,0,0,7,0,5,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step56014 : Forces 14 118 12 [1,3,11,10,0,0,7,0,5,0,9,6,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step96419 : Forces 14 118 13 [1,3,0,10,11,0,7,0,5,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step96420 : Forces 14 118 13 [1,3,12,10,11,0,7,0,5,0,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step138132 : Forces 14 118 14 [1,3,0,10,11,12,7,0,5,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step138133 : Forces 14 118 14 [1,3,13,10,11,12,7,0,5,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step163991 : Forces 14 118 15 [1,3,0,10,11,12,7,13,5,0,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step163992 : Forces 14 118 15 [1,3,14,10,11,12,7,13,5,0,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step163993 : Forces 14 118 15 [1,3,0,10,11,12,7,13,5,14,9,6,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step138134 : Forces 14 118 14 [1,3,0,10,11,12,7,13,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step163991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163992⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163993⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138135 : Forces 14 118 14 [1,3,0,10,11,12,7,0,5,13,9,6,2] [] Required := by
  refine collision 4 7 9 13 30 ?_
  decide +kernel

theorem step96421 : Forces 14 118 13 [1,3,0,10,11,12,7,0,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step138132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138133⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138134⟩, True.intro⟩, step138135⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96422 : Forces 14 118 13 [1,3,0,10,11,0,7,12,5,0,9,6,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step96423 : Forces 14 118 13 [1,3,0,10,11,0,7,0,5,12,9,6,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step56015 : Forces 14 118 12 [1,3,0,10,11,0,7,0,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step96419 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96420⟩, True.intro⟩, True.intro⟩, step96421⟩, True.intro⟩, step96422⟩, True.intro⟩, step96423⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96424 : Forces 14 118 13 [1,3,0,10,0,11,7,0,5,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step96425 : Forces 14 118 13 [1,3,12,10,0,11,7,0,5,0,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step138136 : Forces 14 118 14 [1,3,0,10,12,11,7,0,5,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step138137 : Forces 14 118 14 [1,3,13,10,12,11,7,0,5,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step138138 : Forces 14 118 14 [1,3,0,10,12,11,7,13,5,0,9,6,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step138139 : Forces 14 118 14 [1,3,0,10,12,11,7,0,5,13,9,6,2] [] Required := by
  refine collision 4 7 9 13 30 ?_
  decide +kernel

theorem step96426 : Forces 14 118 13 [1,3,0,10,12,11,7,0,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step138136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138137⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138138⟩, True.intro⟩, step138139⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96427 : Forces 14 118 13 [1,3,0,10,0,11,7,12,5,0,9,6,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step96428 : Forces 14 118 13 [1,3,0,10,0,11,7,0,5,12,9,6,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step56016 : Forces 14 118 12 [1,3,0,10,0,11,7,0,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step96424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96425⟩, True.intro⟩, step96426⟩, True.intro⟩, True.intro⟩, step96427⟩, True.intro⟩, step96428⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96429 : Forces 14 118 13 [1,3,0,10,0,0,7,11,5,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step96430 : Forces 14 118 13 [1,3,12,10,0,0,7,11,5,0,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step138140 : Forces 14 118 14 [1,3,0,10,12,0,7,11,5,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step138141 : Forces 14 118 14 [1,3,13,10,12,0,7,11,5,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step163994 : Forces 14 118 15 [1,3,0,10,12,13,7,11,5,0,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step163995 : Forces 14 118 15 [1,3,14,10,12,13,7,11,5,0,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step163996 : Forces 14 118 15 [1,3,0,10,12,13,7,11,5,14,9,6,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step138142 : Forces 14 118 14 [1,3,0,10,12,13,7,11,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step163994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163995⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163996⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138143 : Forces 14 118 14 [1,3,0,10,12,0,7,11,5,13,9,6,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step96431 : Forces 14 118 13 [1,3,0,10,12,0,7,11,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step138140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138141⟩, True.intro⟩, True.intro⟩, step138142⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138143⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138144 : Forces 14 118 14 [1,3,0,10,0,12,7,11,5,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step138145 : Forces 14 118 14 [1,3,13,10,0,12,7,11,5,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step138146 : Forces 14 118 14 [1,3,0,10,13,12,7,11,5,0,9,6,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step138147 : Forces 14 118 14 [1,3,0,10,0,12,7,11,5,13,9,6,2] [] Required := by
  refine collision 5 8 9 13 30 ?_
  decide +kernel

theorem step96432 : Forces 14 118 13 [1,3,0,10,0,12,7,11,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step138144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138145⟩, True.intro⟩, step138146⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138147⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96433 : Forces 14 118 13 [1,3,0,10,0,0,7,11,5,12,9,6,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step56017 : Forces 14 118 12 [1,3,0,10,0,0,7,11,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step96429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96430⟩, True.intro⟩, step96431⟩, step96432⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96433⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56018 : Forces 14 118 12 [1,3,0,10,0,0,7,0,5,11,9,6,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step30333 : Forces 14 118 11 [1,3,0,10,0,0,7,0,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step56013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56014⟩, True.intro⟩, step56015⟩, step56016⟩, True.intro⟩, step56017⟩, True.intro⟩, step56018⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56019 : Forces 14 118 12 [1,3,0,0,10,0,7,0,5,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step56020 : Forces 14 118 12 [1,3,11,0,10,0,7,0,5,0,9,6,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step96434 : Forces 14 118 13 [1,3,0,11,10,0,7,0,5,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step96435 : Forces 14 118 13 [1,3,12,11,10,0,7,0,5,0,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step138148 : Forces 14 118 14 [1,3,0,11,10,12,7,0,5,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step138149 : Forces 14 118 14 [1,3,13,11,10,12,7,0,5,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step163997 : Forces 14 118 15 [1,3,0,11,10,12,7,13,5,0,9,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step163998 : Forces 14 118 15 [1,3,14,11,10,12,7,13,5,0,9,6,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step163999 : Forces 14 118 15 [1,3,0,11,10,12,7,13,5,14,9,6,2] [] Required := by
  refine collision 4 7 9 12 29 ?_
  decide +kernel

theorem step138150 : Forces 14 118 14 [1,3,0,11,10,12,7,13,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step163997 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163998⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163999⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138151 : Forces 14 118 14 [1,3,0,11,10,12,7,0,5,13,9,6,2] [] Required := by
  refine collision 4 6 9 11 22 ?_
  decide +kernel

theorem step96436 : Forces 14 118 13 [1,3,0,11,10,12,7,0,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step138148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138149⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138150⟩, True.intro⟩, step138151⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96437 : Forces 14 118 13 [1,3,0,11,10,0,7,12,5,0,9,6,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step96438 : Forces 14 118 13 [1,3,0,11,10,0,7,0,5,12,9,6,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step56021 : Forces 14 118 12 [1,3,0,11,10,0,7,0,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step96434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96435⟩, True.intro⟩, True.intro⟩, step96436⟩, True.intro⟩, step96437⟩, True.intro⟩, step96438⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96439 : Forces 14 118 13 [1,3,0,0,10,11,7,0,5,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step96440 : Forces 14 118 13 [1,3,12,0,10,11,7,0,5,0,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step138152 : Forces 14 118 14 [1,3,0,12,10,11,7,0,5,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step138153 : Forces 14 118 14 [1,3,13,12,10,11,7,0,5,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step138154 : Forces 14 118 14 [1,3,0,12,10,11,7,13,5,0,9,6,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step138155 : Forces 14 118 14 [1,3,0,12,10,11,7,0,5,13,9,6,2] [] Required := by
  refine collision 4 7 9 12 28 ?_
  decide +kernel

theorem step96441 : Forces 14 118 13 [1,3,0,12,10,11,7,0,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step138152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138153⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138154⟩, True.intro⟩, step138155⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96442 : Forces 14 118 13 [1,3,0,0,10,11,7,12,5,0,9,6,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step96443 : Forces 14 118 13 [1,3,0,0,10,11,7,0,5,12,9,6,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step56022 : Forces 14 118 12 [1,3,0,0,10,11,7,0,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step96439 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96440⟩, step96441⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96442⟩, True.intro⟩, step96443⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96444 : Forces 14 118 13 [1,3,0,0,10,0,7,11,5,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step96445 : Forces 14 118 13 [1,3,12,0,10,0,7,11,5,0,9,6,2] [] Required := by
  refine collision 1 3 10 12 15 ?_
  decide +kernel

theorem step138156 : Forces 14 118 14 [1,3,0,12,10,0,7,11,5,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step138157 : Forces 14 118 14 [1,3,13,12,10,0,7,11,5,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step138158 : Forces 14 118 14 [1,3,0,12,10,13,7,11,5,0,9,6,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step138159 : Forces 14 118 14 [1,3,0,12,10,0,7,11,5,13,9,6,2] [] Required := by
  refine collision 3 5 9 11 22 ?_
  decide +kernel

theorem step96446 : Forces 14 118 13 [1,3,0,12,10,0,7,11,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step138156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138157⟩, True.intro⟩, True.intro⟩, step138158⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138159⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96447 : Forces 14 118 13 [1,3,0,0,10,12,7,11,5,0,9,6,2] [] Required := by
  refine priced 10003 [(667,p 0x366a922d4814a38f2c518828c2),(1333,p 0xa94a48b1c318818c2)] ?_
  decide +kernel

theorem step96448 : Forces 14 118 13 [1,3,0,0,10,0,7,11,5,12,9,6,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step56023 : Forces 14 118 12 [1,3,0,0,10,0,7,11,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step96444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step96445⟩, step96446⟩, True.intro⟩, step96447⟩, True.intro⟩, True.intro⟩, True.intro⟩, step96448⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56024 : Forces 14 118 12 [1,3,0,0,10,0,7,0,5,11,9,6,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step30334 : Forces 14 118 11 [1,3,0,0,10,0,7,0,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step56019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56020⟩, step56021⟩, True.intro⟩, step56022⟩, True.intro⟩, step56023⟩, True.intro⟩, step56024⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30335 : Forces 14 118 11 [1,3,0,0,0,10,7,0,5,0,9,6,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step30336 : Forces 14 118 11 [1,3,0,0,0,0,7,10,5,0,9,6,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step30337 : Forces 14 118 11 [1,3,0,0,0,0,7,0,5,10,9,6,2] [] Required := by
  refine collision 8 10 10 12 15 ?_
  decide +kernel

theorem step16414 : Forces 14 118 10 [1,3,0,0,0,0,7,0,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step30331 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30332⟩, step30333⟩, step30334⟩, step30335⟩, True.intro⟩, step30336⟩, True.intro⟩, step30337⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16415 : Forces 14 118 10 [1,3,0,0,0,0,0,7,5,0,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a9055344f34518828c2),(2,p 0x1b6ca52452904d13cd24418820c2),(2,p 0x36529444f3491c318818c2)] ?_
  decide +kernel

theorem step16416 : Forces 14 118 10 [1,3,9,0,0,0,0,7,5,0,0,6,2] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step30338 : Forces 14 118 11 [1,3,0,9,0,0,0,7,5,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a9a2394834518828c2),(2,p 0xdb6529229482689e314824418820c2),(2,p 0x6ca52889e314a1c318818c2)] ?_
  decide +kernel

theorem step30339 : Forces 14 118 11 [1,3,10,9,0,0,0,7,5,0,0,6,2] [] Required := by
  refine priced 10001 [(1429,p 0xdae529229482689a2948),(1428,p 0xdaa529229482269a2948)] ?_
  decide +kernel

theorem step56025 : Forces 14 118 12 [1,3,0,9,10,0,0,7,5,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c8314398834518828c2),(2,p 0x6db294914a413447314318824418820c2),(2,p 0x6ca52889e318a1c318818c2)] ?_
  decide +kernel

theorem step56026 : Forces 14 118 12 [1,3,11,9,10,0,0,7,5,0,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x6db294914a4134473143188)] ?_
  decide +kernel

theorem step56027 : Forces 14 118 12 [1,3,0,9,10,11,0,7,5,0,0,6,2] [] Required := by
  refine priced 10003 [(741,p 0x36d9aa48d520a92730939441c834618830c2),(185,p 0x6d529492641cc24418820c2),(185,p 0xb5ac39ce),(370,p 0x5ad6)] ?_
  decide +kernel

theorem step138160 : Forces 14 118 14 [1,3,0,9,10,0,11,7,5,0,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step138161 : Forces 14 118 14 [1,3,13,9,10,0,11,7,5,0,0,6,2] [] Required := by
  refine priced 3 [(1,p 0xdaa529229481e318a)] ?_
  decide +kernel

theorem step138162 : Forces 14 118 14 [1,3,0,9,10,13,11,7,5,0,0,6,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step138163 : Forces 14 118 14 [1,3,0,9,10,0,11,7,5,13,0,6,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step138164 : Forces 14 118 14 [1,3,0,9,10,0,11,7,5,0,13,6,2] [] Required := by
  refine collision 3 5 10 12 19 ?_
  decide +kernel

theorem step96449 : Forces 14 118 13 [1,3,0,9,10,0,11,7,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step138160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138161⟩, True.intro⟩, True.intro⟩, step138162⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138163⟩, step138164⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56028 : Forces 14 118 12 [1,3,0,9,10,0,11,7,5,0,0,6,2] [] Required := by
  refine advance 7 9 ?_ step96449
  decide +kernel

theorem step56029 : Forces 14 118 12 [1,3,0,9,10,0,0,7,5,11,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c8314398834518828c2)] ?_
  decide +kernel

theorem step56030 : Forces 14 118 12 [1,3,0,9,10,0,0,7,5,0,11,6,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step30340 : Forces 14 118 11 [1,3,0,9,10,0,0,7,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step56025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56026⟩, True.intro⟩, True.intro⟩, step56027⟩, step56028⟩, True.intro⟩, True.intro⟩, step56029⟩, step56030⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56031 : Forces 14 118 12 [1,3,0,9,0,10,0,7,5,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e622394834518828c2),(2,p 0x6db294914a41320e61e314824418820c2),(2,p 0x365294447398314a1c318818c2)] ?_
  decide +kernel

theorem step56032 : Forces 14 118 12 [1,3,11,9,0,10,0,7,5,0,0,6,2] [] Required := by
  refine priced 5 [(1,p 0x6d7294914a41320e61a3148),(1,p 0x5ca528294a)] ?_
  decide +kernel

theorem step56033 : Forces 14 118 12 [1,3,0,9,11,10,0,7,5,0,0,6,2] [] Required := by
  refine priced 10003 [(741,p 0x36d9aa48d520a92730939441c834618830c2),(185,p 0x6d529492641cc24418820c2),(185,p 0xb5ac39ce),(370,p 0x5ad6)] ?_
  decide +kernel

theorem step138165 : Forces 14 118 14 [1,3,0,9,0,10,11,7,5,0,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step138166 : Forces 14 118 14 [1,3,13,9,0,10,11,7,5,0,0,6,2] [] Required := by
  refine priced 3 [(1,p 0xdaa529229481a2948)] ?_
  decide +kernel

theorem step138167 : Forces 14 118 14 [1,3,0,9,13,10,11,7,5,0,0,6,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step138168 : Forces 14 118 14 [1,3,0,9,0,10,11,7,5,13,0,6,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step138169 : Forces 14 118 14 [1,3,0,9,0,10,11,7,5,0,13,6,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step96450 : Forces 14 118 13 [1,3,0,9,0,10,11,7,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step138165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138166⟩, True.intro⟩, step138167⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138168⟩, step138169⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56034 : Forces 14 118 12 [1,3,0,9,0,10,11,7,5,0,0,6,2] [] Required := by
  refine advance 7 9 ?_ step96450
  decide +kernel

theorem step56035 : Forces 14 118 12 [1,3,0,9,0,10,0,7,5,11,0,6,2] [] Required := by
  refine priced 10002 [(573,p 0x366ad435691ab41528e626394834618830c2),(104,p 0x1b356a18b49524e61e314824418820c2),(208,p 0x1b356a16b49324e61a314824418820c2),(209,p 0xd96b51320e61a294824418820c2)] ?_
  decide +kernel

theorem step138170 : Forces 14 118 14 [1,3,0,9,0,10,0,7,5,0,11,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step138171 : Forces 14 118 14 [1,3,13,9,0,10,0,7,5,0,11,6,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step164000 : Forces 14 118 15 [1,3,0,9,13,10,0,7,5,0,11,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step164001 : Forces 14 118 15 [1,3,14,9,13,10,0,7,5,0,11,6,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step174966 : Forces 14 118 16 [1,3,0,9,13,10,14,7,5,0,11,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step174967 : Forces 14 118 16 [1,3,15,9,13,10,14,7,5,0,11,6,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step174968 : Forces 14 118 16 [1,3,0,9,13,10,14,7,5,15,11,6,2] [] Required := by
  refine collision 3 6 9 12 32 ?_
  decide +kernel

theorem step164002 : Forces 14 118 15 [1,3,0,9,13,10,14,7,5,0,11,6,2] [] Required := by
  refine splitGap ?_ step174966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174967⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174968⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164003 : Forces 14 118 15 [1,3,0,9,13,10,0,7,5,14,11,6,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step138172 : Forces 14 118 14 [1,3,0,9,13,10,0,7,5,0,11,6,2] [] Required := by
  refine splitGap ?_ step164000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164001⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164002⟩, True.intro⟩, True.intro⟩, step164003⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164004 : Forces 14 118 15 [1,3,0,9,0,10,13,7,5,0,11,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step164005 : Forces 14 118 15 [1,3,14,9,0,10,13,7,5,0,11,6,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step164006 : Forces 14 118 15 [1,3,0,9,14,10,13,7,5,0,11,6,2] [] Required := by
  refine collision 3 5 5 7 23 ?_
  decide +kernel

theorem step164007 : Forces 14 118 15 [1,3,0,9,0,10,13,7,5,14,11,6,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step138173 : Forces 14 118 14 [1,3,0,9,0,10,13,7,5,0,11,6,2] [] Required := by
  refine splitGap ?_ step164004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164005⟩, True.intro⟩, step164006⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164007⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138174 : Forces 14 118 14 [1,3,0,9,0,10,0,7,5,13,11,6,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step96451 : Forces 14 118 13 [1,3,0,9,0,10,0,7,5,0,11,6,2] [] Required := by
  refine splitGap ?_ step138170 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138171⟩, True.intro⟩, step138172⟩, True.intro⟩, step138173⟩, True.intro⟩, True.intro⟩, step138174⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56036 : Forces 14 118 12 [1,3,0,9,0,10,0,7,5,0,11,6,2] [] Required := by
  refine advance 7 9 ?_ step96451
  decide +kernel

theorem step30341 : Forces 14 118 11 [1,3,0,9,0,10,0,7,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step56031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56032⟩, True.intro⟩, step56033⟩, True.intro⟩, step56034⟩, True.intro⟩, True.intro⟩, step56035⟩, step56036⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56037 : Forces 14 118 12 [1,3,0,9,0,0,10,7,5,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step56038 : Forces 14 118 12 [1,3,11,9,0,0,10,7,5,0,0,6,2] [] Required := by
  refine priced 3 [(1,p 0x36a94a48a5208962948)] ?_
  decide +kernel

theorem step138175 : Forces 14 118 14 [1,3,0,9,11,0,10,7,5,0,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step138176 : Forces 14 118 14 [1,3,13,9,11,0,10,7,5,0,0,6,2] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step164008 : Forces 14 118 15 [1,3,0,9,11,13,10,7,5,0,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step164009 : Forces 14 118 15 [1,3,14,9,11,13,10,7,5,0,0,6,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step164010 : Forces 14 118 15 [1,3,0,9,11,13,10,7,5,14,0,6,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad034518828c2)] ?_
  decide +kernel

theorem step164011 : Forces 14 118 15 [1,3,0,9,11,13,10,7,5,0,14,6,2] [] Required := by
  refine collision 6 9 10 13 22 ?_
  decide +kernel

theorem step138177 : Forces 14 118 14 [1,3,0,9,11,13,10,7,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step164008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164009⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164010⟩, step164011⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138178 : Forces 14 118 14 [1,3,0,9,11,0,10,7,5,13,0,6,2] [] Required := by
  refine priced 9999 [(833,p 0xd9ab50d5a45ad04c831439882c518828c2),(278,p 0x366ad44c831439882c518828c2)] ?_
  decide +kernel

theorem step164012 : Forces 14 118 15 [1,3,0,9,11,0,10,7,5,0,13,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step164013 : Forces 14 118 15 [1,3,14,9,11,0,10,7,5,0,13,6,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step174969 : Forces 14 118 16 [1,3,0,9,11,14,10,7,5,0,13,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step174970 : Forces 14 118 16 [1,3,15,9,11,14,10,7,5,0,13,6,2] [] Required := by
  refine collision 0 3 10 12 19 ?_
  decide +kernel

theorem step174971 : Forces 14 118 16 [1,3,0,9,11,14,10,7,5,15,13,6,2] [] Required := by
  refine collision 5 9 9 13 36 ?_
  decide +kernel

theorem step164014 : Forces 14 118 15 [1,3,0,9,11,14,10,7,5,0,13,6,2] [] Required := by
  refine splitGap ?_ step174969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174970⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174971⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164015 : Forces 14 118 15 [1,3,0,9,11,0,10,7,5,14,13,6,2] [] Required := by
  refine collision 8 10 10 12 19 ?_
  decide +kernel

theorem step138179 : Forces 14 118 14 [1,3,0,9,11,0,10,7,5,0,13,6,2] [] Required := by
  refine splitGap ?_ step164012 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164013⟩, True.intro⟩, True.intro⟩, step164014⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164015⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96452 : Forces 14 118 13 [1,3,0,9,11,0,10,7,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step138175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138176⟩, True.intro⟩, True.intro⟩, step138177⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138178⟩, step138179⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56039 : Forces 14 118 12 [1,3,0,9,11,0,10,7,5,0,0,6,2] [] Required := by
  refine advance 7 9 ?_ step96452
  decide +kernel

theorem step138180 : Forces 14 118 14 [1,3,0,9,0,11,10,7,5,0,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a90294722394834518828c2),(2,p 0xdb6529229481e314824418820c2),(2,p 0x6ca528314a1c318818c2)] ?_
  decide +kernel

theorem step138181 : Forces 14 118 14 [1,3,13,9,0,11,10,7,5,0,0,6,2] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step138182 : Forces 14 118 14 [1,3,0,9,13,11,10,7,5,0,0,6,2] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step138183 : Forces 14 118 14 [1,3,0,9,0,11,10,7,5,13,0,6,2] [] Required := by
  refine priced 50 [(1,p 0xd9ab50d5a46ad02d6726414834618830c2),(1,p 0xd9ab50d5a46ad02d6726414834518828c2),(1,p 0x6cd5a86ad2356826414834518828c2),(3,p 0x1b2d6a1a294824418820c2)] ?_
  decide +kernel

theorem step138184 : Forces 14 118 14 [1,3,0,9,0,11,10,7,5,0,13,6,2] [] Required := by
  refine collision 5 7 10 13 21 ?_
  decide +kernel

theorem step96453 : Forces 14 118 13 [1,3,0,9,0,11,10,7,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step138180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138181⟩, True.intro⟩, step138182⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138183⟩, step138184⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56040 : Forces 14 118 12 [1,3,0,9,0,11,10,7,5,0,0,6,2] [] Required := by
  refine advance 7 9 ?_ step96453
  decide +kernel

theorem step56041 : Forces 14 118 12 [1,3,0,9,0,0,10,7,5,11,0,6,2] [] Required := by
  refine priced 9997 [(221,p 0x366ad435691ab40b59caa6414834618830c2),(73,p 0x366ad435691ab40b59caa6414834518828c2),(441,p 0x1b356a1ab48b5a09a239482c518828c2),(441,p 0x6cb5a889a294824418820c2)] ?_
  decide +kernel

theorem step56042 : Forces 14 118 12 [1,3,0,9,0,0,10,7,5,0,11,6,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step30342 : Forces 14 118 11 [1,3,0,9,0,0,10,7,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step56037 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56038⟩, True.intro⟩, step56039⟩, step56040⟩, True.intro⟩, True.intro⟩, True.intro⟩, step56041⟩, step56042⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30343 : Forces 14 118 11 [1,3,0,9,0,0,0,7,5,10,0,6,2] [] Required := by
  refine priced 10002 [(313,p 0x6cd5a86ad235682aaa2414834618830c2),(156,p 0x6cd5a86ad235682aaa2414834518828c2),(312,p 0x6cd5a86ad22d682a9a231482c518828c2),(313,p 0x1b2d6a2689a294824418820c2)] ?_
  decide +kernel

theorem step56043 : Forces 14 118 12 [1,3,0,9,0,0,0,7,5,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a9a2394834518828c2),(2,p 0x36529229482689e314824418820c2),(2,p 0xa52889e314a1c318818c2)] ?_
  decide +kernel

theorem step56044 : Forces 14 118 12 [1,3,11,9,0,0,0,7,5,0,10,6,2] [] Required := by
  refine priced 8 [(1,p 0x2e529229482679a2948),(1,p 0x1529492269a2948),(1,p 0x152949226962948)] ?_
  decide +kernel

theorem step138185 : Forces 14 118 14 [1,3,0,9,11,0,0,7,5,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a4154c8314398834518828c2),(2,p 0x1b294914a413447314318824418820c2),(2,p 0xa52889e318a1c318818c2)] ?_
  decide +kernel

theorem step138186 : Forces 14 118 14 [1,3,13,9,11,0,0,7,5,0,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step164016 : Forces 14 118 15 [1,3,0,9,11,13,0,7,5,0,10,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step164017 : Forces 14 118 15 [1,3,14,9,11,13,0,7,5,0,10,6,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step174972 : Forces 14 118 16 [1,3,0,9,11,13,14,7,5,0,10,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step174973 : Forces 14 118 16 [1,3,15,9,11,13,14,7,5,0,10,6,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step174974 : Forces 14 118 16 [1,3,0,9,11,13,14,7,5,15,10,6,2] [] Required := by
  refine collision 3 6 9 13 33 ?_
  decide +kernel

theorem step164018 : Forces 14 118 15 [1,3,0,9,11,13,14,7,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step174972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174973⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174974⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164019 : Forces 14 118 15 [1,3,0,9,11,13,0,7,5,14,10,6,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step138187 : Forces 14 118 14 [1,3,0,9,11,13,0,7,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step164016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164017⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164018⟩, True.intro⟩, True.intro⟩, step164019⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138188 : Forces 14 118 14 [1,3,0,9,11,0,13,7,5,0,10,6,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step138189 : Forces 14 118 14 [1,3,0,9,11,0,0,7,5,13,10,6,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step96454 : Forces 14 118 13 [1,3,0,9,11,0,0,7,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step138185 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138186⟩, True.intro⟩, True.intro⟩, step138187⟩, step138188⟩, True.intro⟩, True.intro⟩, step138189⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56045 : Forces 14 118 12 [1,3,0,9,11,0,0,7,5,0,10,6,2] [] Required := by
  refine advance 7 9 ?_ step96454
  decide +kernel

theorem step138190 : Forces 14 118 14 [1,3,0,9,0,11,0,7,5,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step138191 : Forces 14 118 14 [1,3,13,9,0,11,0,7,5,0,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step164020 : Forces 14 118 15 [1,3,0,9,13,11,0,7,5,0,10,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step164021 : Forces 14 118 15 [1,3,14,9,13,11,0,7,5,0,10,6,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step174975 : Forces 14 118 16 [1,3,0,9,13,11,14,7,5,0,10,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step174976 : Forces 14 118 16 [1,3,15,9,13,11,14,7,5,0,10,6,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step174977 : Forces 14 118 16 [1,3,0,9,13,11,14,7,5,15,10,6,2] [] Required := by
  refine collision 3 6 9 13 33 ?_
  decide +kernel

theorem step164022 : Forces 14 118 15 [1,3,0,9,13,11,14,7,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step174975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174976⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174977⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164023 : Forces 14 118 15 [1,3,0,9,13,11,0,7,5,14,10,6,2] [] Required := by
  refine collision 4 6 9 11 24 ?_
  decide +kernel

theorem step138192 : Forces 14 118 14 [1,3,0,9,13,11,0,7,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step164020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164021⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164022⟩, True.intro⟩, True.intro⟩, step164023⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164024 : Forces 14 118 15 [1,3,0,9,0,11,13,7,5,0,10,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step164025 : Forces 14 118 15 [1,3,14,9,0,11,13,7,5,0,10,6,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step164026 : Forces 14 118 15 [1,3,0,9,14,11,13,7,5,0,10,6,2] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step164027 : Forces 14 118 15 [1,3,0,9,0,11,13,7,5,14,10,6,2] [] Required := by
  refine collision 5 7 9 11 24 ?_
  decide +kernel

theorem step138193 : Forces 14 118 14 [1,3,0,9,0,11,13,7,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step164024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164025⟩, True.intro⟩, step164026⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164027⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138194 : Forces 14 118 14 [1,3,0,9,0,11,0,7,5,13,10,6,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step96455 : Forces 14 118 13 [1,3,0,9,0,11,0,7,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step138190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138191⟩, True.intro⟩, step138192⟩, True.intro⟩, step138193⟩, True.intro⟩, True.intro⟩, step138194⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56046 : Forces 14 118 12 [1,3,0,9,0,11,0,7,5,0,10,6,2] [] Required := by
  refine advance 7 9 ?_ step96455
  decide +kernel

theorem step56047 : Forces 14 118 12 [1,3,0,9,0,0,11,7,5,0,10,6,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step56048 : Forces 14 118 12 [1,3,0,9,0,0,0,7,5,11,10,6,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step30344 : Forces 14 118 11 [1,3,0,9,0,0,0,7,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step56043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56044⟩, True.intro⟩, step56045⟩, step56046⟩, step56047⟩, True.intro⟩, True.intro⟩, step56048⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16417 : Forces 14 118 10 [1,3,0,9,0,0,0,7,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step30338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30339⟩, True.intro⟩, step30340⟩, step30341⟩, step30342⟩, True.intro⟩, True.intro⟩, step30343⟩, step30344⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30345 : Forces 14 118 11 [1,3,0,0,9,0,0,7,5,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a990628f34518828c2),(2,p 0xdb6529229482688e628d24418820c2),(2,p 0x1b294a2278c62891c318818c2)] ?_
  decide +kernel

theorem step30346 : Forces 14 118 11 [1,3,10,0,9,0,0,7,5,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x2e52943c63182108)] ?_
  decide +kernel

theorem step56049 : Forces 14 118 12 [1,3,0,10,9,0,0,7,5,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c8314398834518828c2),(2,p 0x6db294914a413447314318824418820c2),(2,p 0x6ca52889e318a1c318818c2)] ?_
  decide +kernel

theorem step56050 : Forces 14 118 12 [1,3,11,10,9,0,0,7,5,0,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x6db294914a4134473143188)] ?_
  decide +kernel

theorem step56051 : Forces 14 118 12 [1,3,0,10,9,11,0,7,5,0,0,6,2] [] Required := by
  refine priced 10003 [(741,p 0x36d9aa48d520a92730939441c834618830c2),(185,p 0x6d529492641cc24418820c2),(185,p 0xb5ac39ce),(370,p 0x5ad6)] ?_
  decide +kernel

theorem step138195 : Forces 14 118 14 [1,3,0,10,9,0,11,7,5,0,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step138196 : Forces 14 118 14 [1,3,13,10,9,0,11,7,5,0,0,6,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step164028 : Forces 14 118 15 [1,3,0,10,9,13,11,7,5,0,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step164029 : Forces 14 118 15 [1,3,14,10,9,13,11,7,5,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step164030 : Forces 14 118 15 [1,3,0,10,9,13,11,7,5,14,0,6,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step164031 : Forces 14 118 15 [1,3,0,10,9,13,11,7,5,0,14,6,2] [] Required := by
  refine collision 4 6 10 13 22 ?_
  decide +kernel

theorem step138197 : Forces 14 118 14 [1,3,0,10,9,13,11,7,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step164028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164029⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164030⟩, step164031⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138198 : Forces 14 118 14 [1,3,0,10,9,0,11,7,5,13,0,6,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step138199 : Forces 14 118 14 [1,3,0,10,9,0,11,7,5,0,13,6,2] [] Required := by
  refine collision 3 5 10 12 19 ?_
  decide +kernel

theorem step96456 : Forces 14 118 13 [1,3,0,10,9,0,11,7,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step138195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138196⟩, True.intro⟩, True.intro⟩, step138197⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138198⟩, step138199⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56052 : Forces 14 118 12 [1,3,0,10,9,0,11,7,5,0,0,6,2] [] Required := by
  refine advance 7 9 ?_ step96456
  decide +kernel

theorem step56053 : Forces 14 118 12 [1,3,0,10,9,0,0,7,5,11,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c8314398834518828c2)] ?_
  decide +kernel

theorem step56054 : Forces 14 118 12 [1,3,0,10,9,0,0,7,5,0,11,6,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step30347 : Forces 14 118 11 [1,3,0,10,9,0,0,7,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step56049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56050⟩, True.intro⟩, True.intro⟩, step56051⟩, step56052⟩, True.intro⟩, True.intro⟩, step56053⟩, step56054⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56055 : Forces 14 118 12 [1,3,0,0,9,10,0,7,5,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a41524e610728f34518828c2),(2,p 0x6db294914a41320e60e728d24418820c2),(2,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step56056 : Forces 14 118 12 [1,3,11,0,9,10,0,7,5,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xb94a50739c2108)] ?_
  decide +kernel

theorem step56057 : Forces 14 118 12 [1,3,0,11,9,10,0,7,5,0,0,6,2] [] Required := by
  refine priced 10003 [(741,p 0x36d9aa48d520a92730939441c834618830c2),(185,p 0x6d529492641cc24418820c2),(185,p 0xb5ac39ce),(370,p 0x5ad6)] ?_
  decide +kernel

theorem step56058 : Forces 14 118 12 [1,3,0,0,9,10,11,7,5,0,0,6,2] [] Required := by
  refine priced 9998 [(172,p 0x36d9aa48d5205a8e294614a2933c618830c2),(173,p 0x1b6cd5246a902d4714a31134618830c2),(172,p 0x1b6cd5246290294714a31134618830c2),(1207,p 0x36a94a48b1c318818c2)] ?_
  decide +kernel

theorem step56059 : Forces 14 118 12 [1,3,0,0,9,10,0,7,5,11,0,6,2] [] Required := by
  refine priced 73 [(1,p 0x366ad435691ab41728e614729134618830c2),(3,p 0x366ad435691ab41528e612728f34618830c2),(2,p 0x366ad435691ab41528e612728d34518828c2)] ?_
  decide +kernel

theorem step56060 : Forces 14 118 12 [1,3,0,0,9,10,0,7,5,0,11,6,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step30348 : Forces 14 118 11 [1,3,0,0,9,10,0,7,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step56055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56056⟩, step56057⟩, True.intro⟩, True.intro⟩, step56058⟩, True.intro⟩, True.intro⟩, step56059⟩, step56060⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56061 : Forces 14 118 12 [1,3,0,0,9,0,10,7,5,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step56062 : Forces 14 118 12 [1,3,11,0,9,0,10,7,5,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xb94a5063182108)] ?_
  decide +kernel

theorem step138200 : Forces 14 118 14 [1,3,0,11,9,0,10,7,5,0,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step138201 : Forces 14 118 14 [1,3,13,11,9,0,10,7,5,0,0,6,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step138202 : Forces 14 118 14 [1,3,0,11,9,13,10,7,5,0,0,6,2] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step138203 : Forces 14 118 14 [1,3,0,11,9,0,10,7,5,13,0,6,2] [] Required := by
  refine priced 9999 [(833,p 0xd9ab50d5a45ad04c831439882c518828c2),(278,p 0x366ad44c831439882c518828c2)] ?_
  decide +kernel

theorem step164032 : Forces 14 118 15 [1,3,0,11,9,0,10,7,5,0,13,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step164033 : Forces 14 118 15 [1,3,14,11,9,0,10,7,5,0,13,6,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step174978 : Forces 14 118 16 [1,3,0,11,9,14,10,7,5,0,13,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step174979 : Forces 14 118 16 [1,3,15,11,9,14,10,7,5,0,13,6,2] [] Required := by
  refine collision 0 3 10 12 19 ?_
  decide +kernel

theorem step174980 : Forces 14 118 16 [1,3,0,11,9,14,10,7,5,15,13,6,2] [] Required := by
  refine collision 5 9 9 13 36 ?_
  decide +kernel

theorem step164034 : Forces 14 118 15 [1,3,0,11,9,14,10,7,5,0,13,6,2] [] Required := by
  refine splitGap ?_ step174978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174979⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174980⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164035 : Forces 14 118 15 [1,3,0,11,9,0,10,7,5,14,13,6,2] [] Required := by
  refine collision 8 10 10 12 19 ?_
  decide +kernel

theorem step138204 : Forces 14 118 14 [1,3,0,11,9,0,10,7,5,0,13,6,2] [] Required := by
  refine splitGap ?_ step164032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164033⟩, True.intro⟩, True.intro⟩, step164034⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164035⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step96457 : Forces 14 118 13 [1,3,0,11,9,0,10,7,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step138200 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138201⟩, True.intro⟩, True.intro⟩, step138202⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138203⟩, step138204⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56063 : Forces 14 118 12 [1,3,0,11,9,0,10,7,5,0,0,6,2] [] Required := by
  refine advance 7 9 ?_ step96457
  decide +kernel

theorem step56064 : Forces 14 118 12 [1,3,0,0,9,11,10,7,5,0,0,6,2] [] Required := by
  refine priced 9998 [(172,p 0x36d9aa48d5205a8e294614a2933c618830c2),(173,p 0x1b6cd5246a902d4714a31134618830c2),(172,p 0x1b6cd5246290294714a31134618830c2),(1207,p 0x36a94a48b1c318818c2)] ?_
  decide +kernel

theorem step56065 : Forces 14 118 12 [1,3,0,0,9,0,10,7,5,11,0,6,2] [] Required := by
  refine priced 21 [(1,p 0x1b356a1ab48c5a0a92628f34518828c2),(1,p 0x1b356a1ab48b5a0990628f2c518828c2)] ?_
  decide +kernel

theorem step56066 : Forces 14 118 12 [1,3,0,0,9,0,10,7,5,0,11,6,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step30349 : Forces 14 118 11 [1,3,0,0,9,0,10,7,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step56061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56062⟩, step56063⟩, True.intro⟩, step56064⟩, True.intro⟩, True.intro⟩, True.intro⟩, step56065⟩, step56066⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30350 : Forces 14 118 11 [1,3,0,0,9,0,0,7,5,10,0,6,2] [] Required := by
  refine priced 9997 [(67,p 0x6cd5a86ad235682ea94629134618830c2),(266,p 0x6cd5a86ad235682aa92628f34618830c2),(334,p 0x6cd5a86ad22d682a990628d2c518828c2),(266,p 0x6cd5a862d22d682a990628d2c518828c2),(200,p 0x2d6b2268c62891c318818c2)] ?_
  decide +kernel

theorem step56067 : Forces 14 118 12 [1,3,0,0,9,0,0,7,5,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a990628f34518828c2),(2,p 0x36529229482688e628d24418820c2),(2,p 0x294a2278c62891c318818c2)] ?_
  decide +kernel

theorem step56068 : Forces 14 118 12 [1,3,11,0,9,0,0,7,5,0,10,6,2] [] Required := by
  refine priced 1 [(1,p 0x52943c63182108)] ?_
  decide +kernel

theorem step138205 : Forces 14 118 14 [1,3,0,11,9,0,0,7,5,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a4154c8314398834518828c2),(2,p 0x1b294914a413447314318824418820c2),(2,p 0xa52889e318a1c318818c2)] ?_
  decide +kernel

theorem step138206 : Forces 14 118 14 [1,3,13,11,9,0,0,7,5,0,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step164036 : Forces 14 118 15 [1,3,0,11,9,13,0,7,5,0,10,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step164037 : Forces 14 118 15 [1,3,14,11,9,13,0,7,5,0,10,6,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step174981 : Forces 14 118 16 [1,3,0,11,9,13,14,7,5,0,10,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step174982 : Forces 14 118 16 [1,3,15,11,9,13,14,7,5,0,10,6,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step174983 : Forces 14 118 16 [1,3,0,11,9,13,14,7,5,15,10,6,2] [] Required := by
  refine collision 3 6 9 13 33 ?_
  decide +kernel

theorem step164038 : Forces 14 118 15 [1,3,0,11,9,13,14,7,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step174981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174982⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174983⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164039 : Forces 14 118 15 [1,3,0,11,9,13,0,7,5,14,10,6,2] [] Required := by
  refine priced 58 [(4,p 0xa92730839439c834518828c2),(2,p 0x4c839839ca24418820c2),(2,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step138207 : Forces 14 118 14 [1,3,0,11,9,13,0,7,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step164036 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164037⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164038⟩, True.intro⟩, True.intro⟩, step164039⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138208 : Forces 14 118 14 [1,3,0,11,9,0,13,7,5,0,10,6,2] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step138209 : Forces 14 118 14 [1,3,0,11,9,0,0,7,5,13,10,6,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step96458 : Forces 14 118 13 [1,3,0,11,9,0,0,7,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step138205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138206⟩, True.intro⟩, True.intro⟩, step138207⟩, step138208⟩, True.intro⟩, True.intro⟩, step138209⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56069 : Forces 14 118 12 [1,3,0,11,9,0,0,7,5,0,10,6,2] [] Required := by
  refine advance 7 9 ?_ step96458
  decide +kernel

theorem step138210 : Forces 14 118 14 [1,3,0,0,9,11,0,7,5,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e610728f34518828c2),(2,p 0x1b294914a41320e60e728d24418820c2),(2,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step138211 : Forces 14 118 14 [1,3,13,0,9,11,0,7,5,0,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step164040 : Forces 14 118 15 [1,3,0,13,9,11,0,7,5,0,10,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step164041 : Forces 14 118 15 [1,3,14,13,9,11,0,7,5,0,10,6,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step174984 : Forces 14 118 16 [1,3,0,13,9,11,14,7,5,0,10,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step174985 : Forces 14 118 16 [1,3,15,13,9,11,14,7,5,0,10,6,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step174986 : Forces 14 118 16 [1,3,0,13,9,11,14,7,5,15,10,6,2] [] Required := by
  refine collision 3 6 9 13 33 ?_
  decide +kernel

theorem step164042 : Forces 14 118 15 [1,3,0,13,9,11,14,7,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step174984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174985⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174986⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164043 : Forces 14 118 15 [1,3,0,13,9,11,0,7,5,14,10,6,2] [] Required := by
  refine priced 58 [(4,p 0xa92730839439c834518828c2),(2,p 0x4c839839ca24418820c2),(2,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step138212 : Forces 14 118 14 [1,3,0,13,9,11,0,7,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step164040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164041⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164042⟩, True.intro⟩, True.intro⟩, step164043⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step138213 : Forces 14 118 14 [1,3,0,0,9,11,13,7,5,0,10,6,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step138214 : Forces 14 118 14 [1,3,0,0,9,11,0,7,5,13,10,6,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step96459 : Forces 14 118 13 [1,3,0,0,9,11,0,7,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step138210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138211⟩, step138212⟩, True.intro⟩, True.intro⟩, step138213⟩, True.intro⟩, True.intro⟩, step138214⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56070 : Forces 14 118 12 [1,3,0,0,9,11,0,7,5,0,10,6,2] [] Required := by
  refine advance 7 9 ?_ step96459
  decide +kernel

theorem step56071 : Forces 14 118 12 [1,3,0,0,9,0,11,7,5,0,10,6,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step56072 : Forces 14 118 12 [1,3,0,0,9,0,0,7,5,11,10,6,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step30351 : Forces 14 118 11 [1,3,0,0,9,0,0,7,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step56067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56068⟩, step56069⟩, True.intro⟩, step56070⟩, step56071⟩, True.intro⟩, True.intro⟩, step56072⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16418 : Forces 14 118 10 [1,3,0,0,9,0,0,7,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step30345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30346⟩, step30347⟩, True.intro⟩, step30348⟩, step30349⟩, True.intro⟩, True.intro⟩, step30350⟩, step30351⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
