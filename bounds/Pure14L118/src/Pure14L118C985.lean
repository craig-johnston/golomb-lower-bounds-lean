import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step22310 : Forces 14 118 10 [3,1,0,0,0,0,0,0,5,0,7,6,2] [9] Required := by
  refine priced 58 [(4,p 0xd9aa49755344f34518828c2),(2,p 0xd94a4954d13cd24418820c2),(2,p 0x14a51344f3491c318818c2)] ?_
  decide +kernel

theorem step22311 : Forces 14 118 10 [3,1,9,0,0,0,0,0,5,0,7,6,2] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step22312 : Forces 14 118 10 [3,1,0,9,0,0,0,0,5,0,7,6,2] [] Required := by
  refine priced 10003 [(526,p 0x6cd524ba699e39482c518828c2),(527,p 0x6cd524aa699e31482c518820c2),(526,p 0x133cd14a50e18c4),(1053,p 0x2279a294a),(526,p 0x1e318c)] ?_
  decide +kernel

theorem step22313 : Forces 14 118 10 [3,1,0,0,9,0,0,0,5,0,7,6,2] [] Required := by
  refine priced 9999 [(833,p 0x6cd524ba6990628f2c518828c2),(834,p 0x54a5249a278c628b1c318818c2)] ?_
  decide +kernel

theorem step41806 : Forces 14 118 11 [3,1,0,0,0,9,0,0,5,0,7,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa49cc44f34518828c2),(2,p 0x6ca524aa641cc3cd24418820c2),(2,p 0xa5289a239cc3491c318818c2)] ?_
  decide +kernel

theorem step41807 : Forces 14 118 11 [3,1,10,0,0,9,0,0,5,0,7,6,2] [] Required := by
  refine priced 10 [(1,p 0x366a9255324e61e68a41852082902),(1,p 0x52944d11ce61a2108)] ?_
  decide +kernel

theorem step79976 : Forces 14 118 12 [3,1,0,10,0,9,0,0,5,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step79977 : Forces 14 118 12 [3,1,11,10,0,9,0,0,5,0,7,6,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step79978 : Forces 14 118 12 [3,1,0,10,11,9,0,0,5,0,7,6,2] [] Required := by
  refine priced 20 [(1,p 0x1b35492e992730839439c834618828c2),(1,p 0x1b35492e992730839439c82c518828c2),(2,p 0x2239ce)] ?_
  decide +kernel

theorem step128014 : Forces 14 118 13 [3,1,0,10,0,9,11,0,5,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step128015 : Forces 14 118 13 [3,1,12,10,0,9,11,0,5,0,7,6,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step128016 : Forces 14 118 13 [3,1,0,10,12,9,11,0,5,0,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x366a9254941c4a0c2c518828c2),(2,p 0x4210)] ?_
  decide +kernel

theorem step172467 : Forces 14 118 15 [3,1,0,10,0,9,11,12,5,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step172468 : Forces 14 118 15 [3,1,14,10,0,9,11,12,5,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step172469 : Forces 14 118 15 [3,1,0,10,14,9,11,12,5,0,7,6,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step172470 : Forces 14 118 15 [3,1,0,10,0,9,11,12,5,14,7,6,2] [] Required := by
  refine collision 5 8 8 12 32 ?_
  decide +kernel

theorem step158299 : Forces 14 118 14 [3,1,0,10,0,9,11,12,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step172467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172468⟩, True.intro⟩, step172469⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172470⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128017 : Forces 14 118 13 [3,1,0,10,0,9,11,12,5,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step158299
  decide +kernel

theorem step128018 : Forces 14 118 13 [3,1,0,10,0,9,11,0,5,12,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step79979 : Forces 14 118 12 [3,1,0,10,0,9,11,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step128014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128015⟩, True.intro⟩, step128016⟩, True.intro⟩, True.intro⟩, step128017⟩, True.intro⟩, step128018⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128019 : Forces 14 118 13 [3,1,0,10,0,9,0,11,5,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step128020 : Forces 14 118 13 [3,1,12,10,0,9,0,11,5,0,7,6,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step128021 : Forces 14 118 13 [3,1,0,10,12,9,0,11,5,0,7,6,2] [] Required := by
  refine priced 20 [(2,p 0xd9aa48b520992730839439c82c518828c2),(1,p 0x1ce70e18c4)] ?_
  decide +kernel

theorem step172471 : Forces 14 118 15 [3,1,0,10,0,9,12,11,5,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step172472 : Forces 14 118 15 [3,1,14,10,0,9,12,11,5,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step172473 : Forces 14 118 15 [3,1,0,10,14,9,12,11,5,0,7,6,2] [] Required := by
  refine collision 4 6 6 8 23 ?_
  decide +kernel

theorem step172474 : Forces 14 118 15 [3,1,0,10,0,9,12,11,5,14,7,6,2] [] Required := by
  refine collision 5 7 9 11 21 ?_
  decide +kernel

theorem step158300 : Forces 14 118 14 [3,1,0,10,0,9,12,11,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step172471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172472⟩, True.intro⟩, step172473⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172474⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128022 : Forces 14 118 13 [3,1,0,10,0,9,12,11,5,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step158300
  decide +kernel

theorem step128023 : Forces 14 118 13 [3,1,0,10,0,9,0,11,5,12,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step79980 : Forces 14 118 12 [3,1,0,10,0,9,0,11,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step128019 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128020⟩, True.intro⟩, step128021⟩, True.intro⟩, step128022⟩, True.intro⟩, True.intro⟩, step128023⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79981 : Forces 14 118 12 [3,1,0,10,0,9,0,0,5,11,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step41808 : Forces 14 118 11 [3,1,0,10,0,9,0,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step79976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79977⟩, True.intro⟩, step79978⟩, True.intro⟩, step79979⟩, step79980⟩, True.intro⟩, step79981⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79982 : Forces 14 118 12 [3,1,0,0,10,9,0,0,5,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e610728f34518828c2),(2,p 0x36529255320e60e728d24418820c2),(2,p 0x294a2688e73091c318818c2)] ?_
  decide +kernel

theorem step79983 : Forces 14 118 12 [3,1,11,0,10,9,0,0,5,0,7,6,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step79984 : Forces 14 118 12 [3,1,0,11,10,9,0,0,5,0,7,6,2] [] Required := by
  refine priced 20 [(1,p 0x1b35492e992730839439c834618828c2),(1,p 0x1b35492e992730839439c82c518828c2),(2,p 0x2239ce)] ?_
  decide +kernel

theorem step128024 : Forces 14 118 13 [3,1,0,0,10,9,11,0,5,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step128025 : Forces 14 118 13 [3,1,12,0,10,9,11,0,5,0,7,6,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step128026 : Forces 14 118 13 [3,1,0,12,10,9,11,0,5,0,7,6,2] [] Required := by
  refine priced 9999 [(952,p 0x6cd524b928389418420a2c518828c2),(477,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step128027 : Forces 14 118 13 [3,1,0,0,10,9,11,12,5,0,7,6,2] [] Required := by
  refine priced 10003 [(667,p 0x366a922d4814a38f2c518828c2),(1333,p 0xa94a48b1c318818c2),(667,p 0x2108)] ?_
  decide +kernel

theorem step128028 : Forces 14 118 13 [3,1,0,0,10,9,11,0,5,12,7,6,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step79985 : Forces 14 118 12 [3,1,0,0,10,9,11,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step128024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128025⟩, step128026⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128027⟩, True.intro⟩, step128028⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79986 : Forces 14 118 12 [3,1,0,0,10,9,0,11,5,0,7,6,2] [] Required := by
  refine priced 9999 [(714,p 0x1b35491aa41524e612728f34618828c2),(715,p 0xa52888e730b1c318818c2)] ?_
  decide +kernel

theorem step79987 : Forces 14 118 12 [3,1,0,0,10,9,0,0,5,11,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e610728f34518828c2),(2,p 0x55320e60e728d24418820c2),(2,p 0x2688e73091c318818c2)] ?_
  decide +kernel

theorem step41809 : Forces 14 118 11 [3,1,0,0,10,9,0,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step79982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79983⟩, step79984⟩, True.intro⟩, True.intro⟩, step79985⟩, step79986⟩, True.intro⟩, step79987⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79988 : Forces 14 118 12 [3,1,0,0,0,9,10,0,5,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c4a0c44f34518828c2),(2,p 0x36529254941c420c3cd24418820c2),(2,p 0x294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step79989 : Forces 14 118 12 [3,1,11,0,0,9,10,0,5,0,7,6,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step128029 : Forces 14 118 13 [3,1,0,11,0,9,10,0,5,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step128030 : Forces 14 118 13 [3,1,12,11,0,9,10,0,5,0,7,6,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step172475 : Forces 14 118 15 [3,1,0,11,12,9,10,0,5,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step172476 : Forces 14 118 15 [3,1,14,11,12,9,10,0,5,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step172477 : Forces 14 118 15 [3,1,0,11,12,9,10,14,5,0,7,6,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step172478 : Forces 14 118 15 [3,1,0,11,12,9,10,0,5,14,7,6,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step158301 : Forces 14 118 14 [3,1,0,11,12,9,10,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step172475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172476⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172477⟩, True.intro⟩, step172478⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128031 : Forces 14 118 13 [3,1,0,11,12,9,10,0,5,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step158301
  decide +kernel

theorem step172479 : Forces 14 118 15 [3,1,0,11,0,9,10,12,5,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step172480 : Forces 14 118 15 [3,1,14,11,0,9,10,12,5,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step184609 : Forces 14 118 17 [3,1,0,11,14,9,10,12,5,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step184610 : Forces 14 118 17 [3,1,16,11,14,9,10,12,5,0,7,6,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step184611 : Forces 14 118 17 [3,1,0,11,14,9,10,12,5,16,7,6,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step180239 : Forces 14 118 16 [3,1,0,11,14,9,10,12,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step184609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184610⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184611⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172481 : Forces 14 118 15 [3,1,0,11,14,9,10,12,5,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step180239
  decide +kernel

theorem step172482 : Forces 14 118 15 [3,1,0,11,0,9,10,12,5,14,7,6,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step158302 : Forces 14 118 14 [3,1,0,11,0,9,10,12,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step172479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172480⟩, True.intro⟩, step172481⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172482⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128032 : Forces 14 118 13 [3,1,0,11,0,9,10,12,5,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step158302
  decide +kernel

theorem step128033 : Forces 14 118 13 [3,1,0,11,0,9,10,0,5,12,7,6,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step79990 : Forces 14 118 12 [3,1,0,11,0,9,10,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step128029 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128030⟩, True.intro⟩, step128031⟩, True.intro⟩, True.intro⟩, step128032⟩, True.intro⟩, step128033⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128034 : Forces 14 118 13 [3,1,0,0,11,9,10,0,5,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step128035 : Forces 14 118 13 [3,1,12,0,11,9,10,0,5,0,7,6,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step172483 : Forces 14 118 15 [3,1,0,12,11,9,10,0,5,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step172484 : Forces 14 118 15 [3,1,14,12,11,9,10,0,5,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step172485 : Forces 14 118 15 [3,1,0,12,11,9,10,14,5,0,7,6,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step172486 : Forces 14 118 15 [3,1,0,12,11,9,10,0,5,14,7,6,2] [] Required := by
  refine collision 3 6 8 12 32 ?_
  decide +kernel

theorem step158303 : Forces 14 118 14 [3,1,0,12,11,9,10,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step172483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172484⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172485⟩, True.intro⟩, step172486⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128036 : Forces 14 118 13 [3,1,0,12,11,9,10,0,5,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step158303
  decide +kernel

theorem step128037 : Forces 14 118 13 [3,1,0,0,11,9,10,12,5,0,7,6,2] [] Required := by
  refine priced 10003 [(667,p 0x366a922d4814a38f2c518828c2),(1333,p 0xa94a48b1c318818c2),(667,p 0x2108)] ?_
  decide +kernel

theorem step128038 : Forces 14 118 13 [3,1,0,0,11,9,10,0,5,12,7,6,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step79991 : Forces 14 118 12 [3,1,0,0,11,9,10,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step128034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128035⟩, step128036⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128037⟩, True.intro⟩, step128038⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79992 : Forces 14 118 12 [3,1,0,0,0,9,10,11,5,0,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x6cc52452903cd24418820c2),(1,p 0x52943491c318818c2),(2,p 0x162108)] ?_
  decide +kernel

theorem step79993 : Forces 14 118 12 [3,1,0,0,0,9,10,0,5,11,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c4a0c44f34518828c2),(2,p 0x54941c420c3cd24418820c2),(2,p 0x26420e3491c318818c2)] ?_
  decide +kernel

theorem step41810 : Forces 14 118 11 [3,1,0,0,0,9,10,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step79988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79989⟩, step79990⟩, step79991⟩, True.intro⟩, True.intro⟩, step79992⟩, True.intro⟩, step79993⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41811 : Forces 14 118 11 [3,1,0,0,0,9,0,10,5,0,7,6,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step41812 : Forces 14 118 11 [3,1,0,0,0,9,0,0,5,10,7,6,2] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step22314 : Forces 14 118 10 [3,1,0,0,0,9,0,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step41806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41807⟩, step41808⟩, step41809⟩, True.intro⟩, step41810⟩, step41811⟩, True.intro⟩, step41812⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41813 : Forces 14 118 11 [3,1,0,0,0,0,9,0,5,0,7,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524b94839344f34518828c2),(2,p 0x6ca524a9283913cd24418820c2),(2,p 0xa528990838f3491c318818c2)] ?_
  decide +kernel

theorem step41814 : Forces 14 118 11 [3,1,10,0,0,0,9,0,5,0,7,6,2] [] Required := by
  refine priced 10 [(1,p 0x366a9254941c99e68a41852082902),(1,p 0x52944c841c79a2108)] ?_
  decide +kernel

theorem step79994 : Forces 14 118 12 [3,1,0,10,0,0,9,0,5,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step79995 : Forces 14 118 12 [3,1,11,10,0,0,9,0,5,0,7,6,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step79996 : Forces 14 118 12 [3,1,0,10,11,0,9,0,5,0,7,6,2] [] Required := by
  refine priced 9998 [(690,p 0x1b35492e4a0e4c831439882c518828c2),(344,p 0x1b35492a4a0e4c731439882c518828c2),(345,p 0x4a1018c60e18c4),(690,p 0x8420318c)] ?_
  decide +kernel

theorem step128039 : Forces 14 118 13 [3,1,0,10,0,11,9,0,5,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step128040 : Forces 14 118 13 [3,1,12,10,0,11,9,0,5,0,7,6,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step128041 : Forces 14 118 13 [3,1,0,10,12,11,9,0,5,0,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x366a9254941c4a0c2c518828c2),(2,p 0x4210)] ?_
  decide +kernel

theorem step172487 : Forces 14 118 15 [3,1,0,10,0,11,9,12,5,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step172488 : Forces 14 118 15 [3,1,14,10,0,11,9,12,5,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step184612 : Forces 14 118 17 [3,1,0,10,14,11,9,12,5,0,7,6,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step184613 : Forces 14 118 17 [3,1,16,10,14,11,9,12,5,0,7,6,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step184614 : Forces 14 118 17 [3,1,0,10,14,11,9,12,5,16,7,6,2] [] Required := by
  refine collision 4 7 8 12 34 ?_
  decide +kernel

theorem step180240 : Forces 14 118 16 [3,1,0,10,14,11,9,12,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step184612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184613⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184614⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172489 : Forces 14 118 15 [3,1,0,10,14,11,9,12,5,0,7,6,2] [] Required := by
  refine advance 10 13 ?_ step180240
  decide +kernel

theorem step172490 : Forces 14 118 15 [3,1,0,10,0,11,9,12,5,14,7,6,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step158304 : Forces 14 118 14 [3,1,0,10,0,11,9,12,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step172487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172488⟩, True.intro⟩, step172489⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172490⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128042 : Forces 14 118 13 [3,1,0,10,0,11,9,12,5,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step158304
  decide +kernel

theorem step128043 : Forces 14 118 13 [3,1,0,10,0,11,9,0,5,12,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step79997 : Forces 14 118 12 [3,1,0,10,0,11,9,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step128039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128040⟩, True.intro⟩, step128041⟩, True.intro⟩, True.intro⟩, step128042⟩, True.intro⟩, step128043⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79998 : Forces 14 118 12 [3,1,0,10,0,0,9,11,5,0,7,6,2] [] Required := by
  refine priced 9999 [(833,p 0x1b354916a40a51c9a239482c518828c2),(834,p 0x294a1e294a1c318818c2),(833,p 0x1a294a)] ?_
  decide +kernel

theorem step79999 : Forces 14 118 12 [3,1,0,10,0,0,9,0,5,11,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step41815 : Forces 14 118 11 [3,1,0,10,0,0,9,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step79994 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79995⟩, True.intro⟩, step79996⟩, step79997⟩, True.intro⟩, step79998⟩, True.intro⟩, step79999⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80000 : Forces 14 118 12 [3,1,0,0,10,0,9,0,5,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step80001 : Forces 14 118 12 [3,1,11,0,10,0,9,0,5,0,7,6,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step80002 : Forces 14 118 12 [3,1,0,11,10,0,9,0,5,0,7,6,2] [] Required := by
  refine priced 9998 [(690,p 0x1b35492e4a0e4c831439882c518828c2),(344,p 0x1b35492a4a0e4c731439882c518828c2),(345,p 0x4a1018c60e18c4),(690,p 0x8420318c)] ?_
  decide +kernel

theorem step128044 : Forces 14 118 13 [3,1,0,0,10,11,9,0,5,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step128045 : Forces 14 118 13 [3,1,12,0,10,11,9,0,5,0,7,6,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step128046 : Forces 14 118 13 [3,1,0,12,10,11,9,0,5,0,7,6,2] [] Required := by
  refine priced 9999 [(952,p 0x6cd524b928389418420a2c518828c2),(477,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step128047 : Forces 14 118 13 [3,1,0,0,10,11,9,12,5,0,7,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step128048 : Forces 14 118 13 [3,1,0,0,10,11,9,0,5,12,7,6,2] [] Required := by
  refine collision 4 7 8 12 30 ?_
  decide +kernel

theorem step80003 : Forces 14 118 12 [3,1,0,0,10,11,9,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step128044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128045⟩, step128046⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128047⟩, True.intro⟩, step128048⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80004 : Forces 14 118 12 [3,1,0,0,10,0,9,11,5,0,7,6,2] [] Required := by
  refine priced 9999 [(833,p 0x1b354916a40a51c990628f2c518828c2),(834,p 0xa52878c628b1c318818c2)] ?_
  decide +kernel

theorem step80005 : Forces 14 118 12 [3,1,0,0,10,0,9,0,5,11,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step41816 : Forces 14 118 11 [3,1,0,0,10,0,9,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step80000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80001⟩, step80002⟩, True.intro⟩, step80003⟩, True.intro⟩, step80004⟩, True.intro⟩, step80005⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80006 : Forces 14 118 12 [3,1,0,0,0,10,9,0,5,0,7,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c4a0c44f34518828c2),(2,p 0x36529254941c420c3cd24418820c2),(2,p 0x294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step80007 : Forces 14 118 12 [3,1,11,0,0,10,9,0,5,0,7,6,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step128049 : Forces 14 118 13 [3,1,0,11,0,10,9,0,5,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step128050 : Forces 14 118 13 [3,1,12,11,0,10,9,0,5,0,7,6,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step172491 : Forces 14 118 15 [3,1,0,11,12,10,9,0,5,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step172492 : Forces 14 118 15 [3,1,14,11,12,10,9,0,5,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step172493 : Forces 14 118 15 [3,1,0,11,12,10,9,14,5,0,7,6,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step172494 : Forces 14 118 15 [3,1,0,11,12,10,9,0,5,14,7,6,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step158305 : Forces 14 118 14 [3,1,0,11,12,10,9,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step172491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172492⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172493⟩, True.intro⟩, step172494⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128051 : Forces 14 118 13 [3,1,0,11,12,10,9,0,5,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step158305
  decide +kernel

theorem step128052 : Forces 14 118 13 [3,1,0,11,0,10,9,12,5,0,7,6,2] [] Required := by
  refine priced 10000 [(1111,p 0x36629229481e314824418820c2),(1111,p 0xa528294a1c318818c2),(3334,p 0x294a)] ?_
  decide +kernel

theorem step128053 : Forces 14 118 13 [3,1,0,11,0,10,9,0,5,12,7,6,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step80008 : Forces 14 118 12 [3,1,0,11,0,10,9,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step128049 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128050⟩, True.intro⟩, step128051⟩, True.intro⟩, True.intro⟩, step128052⟩, True.intro⟩, step128053⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128054 : Forces 14 118 13 [3,1,0,0,11,10,9,0,5,0,7,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step128055 : Forces 14 118 13 [3,1,12,0,11,10,9,0,5,0,7,6,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step172495 : Forces 14 118 15 [3,1,0,12,11,10,9,0,5,0,7,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step172496 : Forces 14 118 15 [3,1,14,12,11,10,9,0,5,0,7,6,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step172497 : Forces 14 118 15 [3,1,0,12,11,10,9,14,5,0,7,6,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step172498 : Forces 14 118 15 [3,1,0,12,11,10,9,0,5,14,7,6,2] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step158306 : Forces 14 118 14 [3,1,0,12,11,10,9,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step172495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172496⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172497⟩, True.intro⟩, step172498⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128056 : Forces 14 118 13 [3,1,0,12,11,10,9,0,5,0,7,6,2] [] Required := by
  refine advance 10 12 ?_ step158306
  decide +kernel

theorem step128057 : Forces 14 118 13 [3,1,0,0,11,10,9,12,5,0,7,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step128058 : Forces 14 118 13 [3,1,0,0,11,10,9,0,5,12,7,6,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step80009 : Forces 14 118 12 [3,1,0,0,11,10,9,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step128054 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128055⟩, step128056⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128057⟩, True.intro⟩, step128058⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80010 : Forces 14 118 12 [3,1,0,0,0,10,9,11,5,0,7,6,2] [] Required := by
  refine priced 9 [(1,p 0x6cc52452903cd24418820c2),(1,p 0x52943491c318818c2),(2,p 0x162108)] ?_
  decide +kernel

theorem step80011 : Forces 14 118 12 [3,1,0,0,0,10,9,0,5,11,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c4a0c44f34518828c2),(2,p 0x54941c420c3cd24418820c2),(2,p 0x26420e3491c318818c2)] ?_
  decide +kernel

theorem step41817 : Forces 14 118 11 [3,1,0,0,0,10,9,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step80006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step80007⟩, step80008⟩, step80009⟩, True.intro⟩, True.intro⟩, step80010⟩, True.intro⟩, step80011⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41818 : Forces 14 118 11 [3,1,0,0,0,0,9,10,5,0,7,6,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step41819 : Forces 14 118 11 [3,1,0,0,0,0,9,0,5,10,7,6,2] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step22315 : Forces 14 118 10 [3,1,0,0,0,0,9,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step41813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41814⟩, step41815⟩, step41816⟩, step41817⟩, True.intro⟩, step41818⟩, True.intro⟩, step41819⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22316 : Forces 14 118 10 [3,1,0,0,0,0,0,9,5,0,7,6,2] [] Required := by
  refine priced 9999 [(769,p 0x6cd5246a905534cf2c518828c2),(1539,p 0x1e69648e18c4)] ?_
  decide +kernel

theorem step22317 : Forces 14 118 10 [3,1,0,0,0,0,0,0,5,9,7,6,2] [] Required := by
  refine priced 58 [(4,p 0x1755344f34518828c2),(2,p 0x154d13cd24418820c2),(2,p 0x1344f3491c318818c2)] ?_
  decide +kernel

theorem step12076 : Forces 14 118 9 [3,1,0,0,0,0,0,0,5,0,7,6,2] [] Required := by
  refine splitGap ?_ step22310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22311⟩, step22312⟩, step22313⟩, step22314⟩, step22315⟩, step22316⟩, True.intro⟩, step22317⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5208 : Forces 14 118 8 [3,1,0,0,0,0,0,0,5,0,7,6,2] [] Required := by
  refine advance 11 13 ?_ step12076
  decide +kernel

theorem step2194 : Forces 14 118 7 [3,1,0,0,0,0,0,0,0,5,0,0,2] [6] Required := by
  refine priced 58 [(4,p 0xdb66ad46d755344f34518828c2),(2,p 0xdb66ad45554d13cd24418820c2),(2,p 0x366ad64d344f3491c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step2195 : Forces 14 118 7 [3,1,6,0,0,0,0,0,0,5,0,0,2] [] Required := by
  refine priced 10000 [(333,p 0x6db356a36baaaa278c41862083102),(167,p 0x6db356a2eaaa89e68a41852082902),(167,p 0x6db356a2eaa689e68a41842082102),(166,p 0x6db356a2eaa689e58a41842082102),(334,p 0x6db356a2aaa689e58841842082102),(333,p 0x1b2d6b2689e6962108),(833,p 0x6cb5ac9a279a294a)] ?_
  decide +kernel

theorem step2196 : Forces 14 118 7 [3,1,0,6,0,0,0,0,0,5,0,0,2] [] Required := by
  refine priced 16 [(1,p 0x6db356a36baa9a2394834518828c2),(1,p 0x6db356a2aaa689e314824418820c2)] ?_
  decide +kernel

theorem step5209 : Forces 14 118 8 [3,1,0,0,6,0,0,0,0,5,0,0,2] [7] Required := by
  refine priced 58 [(4,p 0x6db356a36baa990628f34518828c2),(2,p 0x6db356a2aaa688e628d24418820c2),(2,p 0x1b356b269a278c62891c318818c2),(3,p 0x6b18)] ?_
  decide +kernel

theorem step5210 : Forces 14 118 8 [3,1,7,0,6,0,0,0,0,5,0,0,2] [] Required := by
  refine priced 9999 [(408,p 0x36d9ab51b5d54c831478c41852082902),(204,p 0x36d9ab51b5d544831468a41852082902),(204,p 0x36d9ab51b5d344831468a41852082902),(204,p 0x36d9ab51755344831468a41852082902),(409,p 0x6cb5ac9a289e318a),(204,p 0x358c2279a318a),(510,p 0x6b18)] ?_
  decide +kernel

theorem step5211 : Forces 14 118 8 [3,1,0,7,6,0,0,0,0,5,0,0,2] [] Required := by
  refine priced 10003 [(36,p 0x36d9ab51b6db54a31441883c618830c2),(572,p 0x36d9ab51b5d54c8314398834518828c2),(15,p 0x36d9ab51b555448314318824418820c2),(483,p 0x36d9ab515553447314318824418820c2),(16,p 0x1b6cd5a8aaa9a2398a24418820c2),(102,p 0x1b6cd5a8aa689e398a1c318818c2),(44,p 0xd6309a289a318a1c318818c2),(23,p 0xd6309a279a318a1c318818c2),(22,p 0x1ac61321081a318a1c318818c2),(45,p 0xd63042101c318818c2),(23,p 0xc63018c6)] ?_
  decide +kernel

theorem step5212 : Forces 14 118 8 [3,1,0,0,6,7,0,0,0,5,0,0,2] [] Required := by
  refine priced 10002 [(60,p 0x36d9ab51b6d728e61472913c718838c2),(30,p 0x36d9ab51b6d728e614729134618830c2),(631,p 0x36d9ab51b5d524e610728f34618828c2),(90,p 0x36d9ab51755120e610728d24418818c2),(270,p 0x36d9ab51555120e60e728b1c318818c2),(270,p 0xd96b5911ce70e18c4)] ?_
  decide +kernel

theorem step5213 : Forces 14 118 8 [3,1,0,0,6,0,7,0,0,5,0,0,2] [] Required := by
  refine priced 10002 [(656,p 0x36d9ab51b5ca41c990628f34518828c2),(273,p 0x36d9ab51754a41c890628d2c518828c2),(109,p 0x36d9ab5154c841c88e62891c318818c2),(110,p 0x36d96b5154c841c88e62891c318818c2),(109,p 0x36d96b51544841c78e62891c318818c2)] ?_
  decide +kernel

theorem step5214 : Forces 14 118 8 [3,1,0,0,6,0,0,7,0,5,0,0,2] [] Required := by
  refine priced 10002 [(271,p 0x36d9ab51b35282ea92629134618830c2),(147,p 0x36d9ab51b2d282a990628d2c518828c2),(487,p 0x36d9ab517292826890628d2c518828c2),(27,p 0x36d9ab51529282688e628b1c318818c2),(223,p 0x36d9ab51529282288e628b1c318818c2),(98,p 0x365ad6252922318c1c318818c2)] ?_
  decide +kernel

theorem step5215 : Forces 14 118 8 [3,1,0,0,6,0,0,0,7,5,0,0,2] [] Required := by
  refine priced 5002 [(435,p 0x36d9ab50d5a4baa990628f34518828c2),(217,p 0x6cd5ac9a278c62891c318818c2)] ?_
  decide +kernel

theorem step5216 : Forces 14 118 8 [3,1,0,0,6,0,0,0,0,5,7,0,2] [] Required := by
  refine priced 9999 [(192,p 0x366b16358a36baa990628f34518828c2),(577,p 0x366b16358a36ba6890628f2c518820c2),(385,p 0x366b16358a2aaa688e628d24418820c2),(384,p 0x1b358b269a278c62891c318818c2)] ?_
  decide +kernel

theorem step12077 : Forces 14 118 9 [3,1,0,0,6,0,0,0,0,5,0,7,2] [8] Required := by
  refine priced 58 [(4,p 0x1b356a36baa990628f34518828c2),(2,p 0x1b356a2aaa688e628d24418820c2),(2,p 0x356b269a278c62891c318818c2)] ?_
  decide +kernel

theorem step12078 : Forces 14 118 9 [3,1,8,0,6,0,0,0,0,5,0,7,2] [] Required := by
  refine collision 1 3 11 13 9 ?_
  decide +kernel

theorem step12079 : Forces 14 118 9 [3,1,0,8,6,0,0,0,0,5,0,7,2] [] Required := by
  refine priced 16 [(1,p 0xd9ab51b5d54c8314398834518828c2),(1,p 0xd9ab515553447314318824418820c2)] ?_
  decide +kernel

theorem step12080 : Forces 14 118 9 [3,1,0,0,6,8,0,0,0,5,0,7,2] [] Required := by
  refine priced 10001 [(444,p 0xd9ab51b5d528e612728f34618830c2),(167,p 0xd9ab51b5d524e610728f34618828c2),(167,p 0xd9ab51755320e610728d2c518820c2),(444,p 0xd9ab5154d11ce60e728b1c318818c2),(56,p 0xb5ac9a239ce1c318818c2),(444,p 0x4210)] ?_
  decide +kernel

theorem step12081 : Forces 14 118 9 [3,1,0,0,6,0,8,0,0,5,0,7,2] [] Required := by
  refine priced 10000 [(729,p 0xd9ab51b54a41c990628f2c518828c2),(208,p 0xd9ab51754a41c890628d2c518828c2),(105,p 0xd9ab51554941c890628b24418818c2),(208,p 0xd9ab5154c841c88e628b1c318818c2),(104,p 0x5ad64d121071e318a1c318818c2)] ?_
  decide +kernel

theorem step12082 : Forces 14 118 9 [3,1,0,0,6,0,0,8,0,5,0,7,2] [] Required := by
  refine priced 10000 [(190,p 0xd9ab51b35282ea94629134618830c2),(178,p 0xd9ab51b2d282a990628d2c518828c2),(12,p 0xd9ab51729282a890628d2c518820c2),(672,p 0xd9ab517292826890628d2c518820c2),(51,p 0xd9ab51529282288e628b1c318818c2),(164,p 0xd96b51525282278c62891c318818c2)] ?_
  decide +kernel

theorem step12083 : Forces 14 118 9 [3,1,0,0,6,0,0,0,8,5,0,7,2] [] Required := by
  refine priced 20 [(1,p 0xd9ab50d5a4caaa90628f34518828c2),(1,p 0xd9ab50d5a4aaa98e628d2c518828c2),(1,p 0x3c631818c6)] ?_
  decide +kernel

theorem step12084 : Forces 14 118 9 [3,1,0,0,6,0,0,0,0,5,8,7,2] [] Required := by
  refine priced 58 [(4,p 0x36baa990628f34518828c2),(2,p 0x2aaa688e628d24418820c2),(2,p 0x269a278c62891c318818c2)] ?_
  decide +kernel

theorem step5217 : Forces 14 118 8 [3,1,0,0,6,0,0,0,0,5,0,7,2] [] Required := by
  refine splitGap ?_ step12077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step12078⟩, step12079⟩, True.intro⟩, step12080⟩, step12081⟩, step12082⟩, step12083⟩, True.intro⟩, step12084⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2197 : Forces 14 118 7 [3,1,0,0,6,0,0,0,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step5209 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5210⟩, step5211⟩, True.intro⟩, step5212⟩, step5213⟩, step5214⟩, step5215⟩, True.intro⟩, step5216⟩, step5217⟩, True.intro⟩
  decide +kernel

theorem step2198 : Forces 14 118 7 [3,1,0,0,0,6,0,0,0,5,0,0,2] [] Required := by
  refine priced 10003 [(427,p 0x6db356a36baa51cc44f34618830c2),(61,p 0x6db356a36baa51cc44f2c518820c2),(366,p 0x6db356a2eaa641cc44d24418820c2),(122,p 0x6db356a2eaa641cc3cd24418820c2),(122,p 0x6db356a2aaa241cc3cd24418820c2),(243,p 0x6db2d6a2a9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step2199 : Forces 14 118 7 [3,1,0,0,0,0,6,0,0,5,0,0,2] [] Required := by
  refine priced 10002 [(92,p 0x6db356a36b94839344f34518828c2),(642,p 0x6db356a32a94839344f2c518828c2),(46,p 0x6db356a2ea94839344d24418820c2),(46,p 0x6db356a2ea92839144d24418820c2),(367,p 0x6db356a2ea9283913cb24418820c2),(183,p 0x6db2d6a2a890838f3c91c318818c2)] ?_
  decide +kernel

theorem step2200 : Forces 14 118 7 [3,1,0,0,0,0,0,6,0,5,0,0,2] [] Required := by
  refine priced 147 [(3,p 0x6db356a366a505d54d134618830c2),(1,p 0x6db356a366a5055544f34618830c2),(5,p 0x6db356a2e5a5055344d2c518828c2),(2,p 0x6db356a2e52504d144d2c518820c2),(3,p 0x6db356a2a52504513cb24418820c2),(4,p 0x6db356a2a52504513cb24418818c2)] ?_
  decide +kernel

theorem step2201 : Forces 14 118 7 [3,1,0,0,0,0,0,0,6,5,0,0,2] [] Required := by
  refine priced 10002 [(27,p 0x6db356a1ab49b5d554f34618830c2),(438,p 0x6db356a1ab49755544f34518828c2),(411,p 0x6db356a1ab4975533cd34518828c2),(109,p 0x6db356a1ab4955533cb24418820c2),(178,p 0xd96b5913cd2c91c318818c2),(465,p 0xd63079a294a)] ?_
  decide +kernel

theorem step2202 : Forces 14 118 7 [3,1,0,0,0,0,0,0,0,5,6,0,2] [] Required := by
  refine priced 10002 [(536,p 0x6cd62c6b146d755344f34518828c2),(238,p 0x6cd62c6b145d74d144d2c418820c2),(238,p 0x6cd62c6b145d54513cb24418820c2),(59,p 0x6cd62c6b145534513cb24318818c2),(60,p 0x6cd62c6b1455345134b24318818c2),(179,p 0x6cd62c6b1455345134b1c318818c2),(178,p 0x6cd62c6b1455144f34b1c318818c2)] ?_
  decide +kernel

theorem step5218 : Forces 14 118 8 [3,1,0,0,0,0,0,0,0,5,0,6,2] [7] Required := by
  refine priced 58 [(4,p 0x366ad46d755344f34518828c2),(2,p 0x366ad45554d13cd24418820c2),(2,p 0x6ad64d344f3491c318818c2)] ?_
  decide +kernel

theorem step5219 : Forces 14 118 8 [3,1,7,0,0,0,0,0,0,5,0,6,2] [] Required := by
  refine collision 1 3 11 13 8 ?_
  decide +kernel

theorem step5220 : Forces 14 118 8 [3,1,0,7,0,0,0,0,0,5,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x1b356a36baa9a2394834518828c2),(1,p 0x1b356a2aaa689e314824418820c2)] ?_
  decide +kernel

end Pure14L118
