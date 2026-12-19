import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step62615 : Forces 13 101 10 [1,3,0,0,7,5,0,0,0,0,2,6] [9] Required := by
  refine priced 18 [(1,p 0x65965324e610728f2c518828c2),(1,p 0x6594d320e60e728d24418820c2),(1,p 0x329a688e730b1c318818c2)] ?_
  decide +kernel

theorem step62616 : Forces 13 101 10 [1,3,9,0,7,5,0,0,0,0,2,6] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step62617 : Forces 13 101 10 [1,3,0,9,7,5,0,0,0,0,2,6] [] Required := by
  refine priced 40 [(3,p 0x32cb2992730839441c834618830c2),(1,p 0x195d344739839ca24318818c2),(3,p 0xba689e39cc),(1,p 0xba64210)] ?_
  decide +kernel

theorem step115414 : Forces 13 101 11 [1,3,0,0,7,5,9,0,0,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step115415 : Forces 13 101 11 [1,3,10,0,7,5,9,0,0,0,2,6] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step115416 : Forces 13 101 11 [1,3,0,10,7,5,9,0,0,0,2,6] [] Required := by
  refine priced 10 [(1,p 0xcb2b928389418420a34518828c2),(1,p 0xba64210)] ?_
  decide +kernel

theorem step115417 : Forces 13 101 11 [1,3,0,0,7,5,9,10,0,0,2,6] [] Required := by
  refine priced 10002 [(513,p 0x1964c4a05a4e252612929134618830c2),(256,p 0x32b92940d1c318818c2),(1026,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step183274 : Forces 13 101 12 [1,3,0,0,7,5,9,0,10,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step183275 : Forces 13 101 12 [1,3,11,0,7,5,9,0,10,0,2,6] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step359291 : Forces 13 101 14 [1,3,0,11,7,5,9,0,10,0,2,6] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step359292 : Forces 13 101 14 [1,3,13,11,7,5,9,0,10,0,2,6] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step359293 : Forces 13 101 14 [1,3,0,11,7,5,9,13,10,0,2,6] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step359294 : Forces 13 101 14 [1,3,0,11,7,5,9,0,10,13,2,6] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step271038 : Forces 13 101 13 [1,3,0,11,7,5,9,0,10,0,2,6] [] Required := by
  refine splitGap ?_ step359291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359292⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359293⟩, True.intro⟩, step359294⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183276 : Forces 13 101 12 [1,3,0,11,7,5,9,0,10,0,2,6] [] Required := by
  refine advance 4 6 ?_ step271038
  decide +kernel

theorem step183277 : Forces 13 101 12 [1,3,0,0,7,5,9,11,10,0,2,6] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step183278 : Forces 13 101 12 [1,3,0,0,7,5,9,0,10,11,2,6] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step115418 : Forces 13 101 11 [1,3,0,0,7,5,9,0,10,0,2,6] [] Required := by
  refine splitGap ?_ step183274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183275⟩, step183276⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183277⟩, True.intro⟩, step183278⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115419 : Forces 13 101 11 [1,3,0,0,7,5,9,0,0,10,2,6] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step62618 : Forces 13 101 10 [1,3,0,0,7,5,9,0,0,0,2,6] [] Required := by
  refine splitGap ?_ step115414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115415⟩, step115416⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115417⟩, step115418⟩, step115419⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115420 : Forces 13 101 11 [1,3,0,0,7,5,0,9,0,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step115421 : Forces 13 101 11 [1,3,10,0,7,5,0,9,0,0,2,6] [] Required := by
  refine priced 10005 [(455,p 0x1964c4a0992730939478c41862083102),(1818,p 0x2e4a523c73982108),(454,p 0x2a4a523c73982108),(909,p 0xa92948739c2108),(909,p 0x5494a42108),(910,p 0x4a52)] ?_
  decide +kernel

theorem step115422 : Forces 13 101 11 [1,3,0,10,7,5,0,9,0,0,2,6] [] Required := by
  refine priced 9997 [(208,p 0x1964c4a0b92730939441c834618830c2),(625,p 0x1964c4a0992730839441c834618830c2),(1042,p 0x5c94a439ce)] ?_
  decide +kernel

theorem step183279 : Forces 13 101 12 [1,3,0,0,7,5,10,9,0,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step183280 : Forces 13 101 12 [1,3,11,0,7,5,10,9,0,0,2,6] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step183281 : Forces 13 101 12 [1,3,0,11,7,5,10,9,0,0,2,6] [] Required := by
  refine priced 10003 [(741,p 0x65931281693894984a4a34618830c2),(370,p 0x324a521c318818c2)] ?_
  decide +kernel

theorem step359295 : Forces 13 101 14 [1,3,0,0,7,5,10,9,11,0,2,6] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step359296 : Forces 13 101 14 [1,3,13,0,7,5,10,9,11,0,2,6] [] Required := by
  refine priced 10006 [(455,p 0x19314918a40a51c88c41862083102),(1818,p 0xc5282908)] ?_
  decide +kernel

theorem step359297 : Forces 13 101 14 [1,3,0,13,7,5,10,9,11,0,2,6] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step359298 : Forces 13 101 14 [1,3,0,0,7,5,10,9,11,13,2,6] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step271039 : Forces 13 101 13 [1,3,0,0,7,5,10,9,11,0,2,6] [] Required := by
  refine splitGap ?_ step359295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359296⟩, step359297⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359298⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183282 : Forces 13 101 12 [1,3,0,0,7,5,10,9,11,0,2,6] [] Required := by
  refine advance 4 6 ?_ step271039
  decide +kernel

theorem step183283 : Forces 13 101 12 [1,3,0,0,7,5,10,9,0,11,2,6] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step115423 : Forces 13 101 11 [1,3,0,0,7,5,10,9,0,0,2,6] [] Required := by
  refine splitGap ?_ step183279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183280⟩, step183281⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183282⟩, step183283⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183284 : Forces 13 101 12 [1,3,0,0,7,5,0,9,10,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step183285 : Forces 13 101 12 [1,3,11,0,7,5,0,9,10,0,2,6] [] Required := by
  refine priced 9998 [(588,p 0xc98a48c520992730939478c41862083102),(1765,p 0x5a943c73982108),(588,p 0x16a50739c2108)] ?_
  decide +kernel

theorem step183286 : Forces 13 101 12 [1,3,0,11,7,5,0,9,10,0,2,6] [] Required := by
  refine priced 9997 [(625,p 0xc98a48c520b92730939441c834618830c2),(208,p 0xc98a48c520992730839439c834618830c2),(1250,p 0x5294)] ?_
  decide +kernel

theorem step359299 : Forces 13 101 14 [1,3,0,0,7,5,11,9,10,0,2,6] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step359300 : Forces 13 101 14 [1,3,13,0,7,5,11,9,10,0,2,6] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step359301 : Forces 13 101 14 [1,3,0,13,7,5,11,9,10,0,2,6] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step359302 : Forces 13 101 14 [1,3,0,0,7,5,11,9,10,13,2,6] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step271040 : Forces 13 101 13 [1,3,0,0,7,5,11,9,10,0,2,6] [] Required := by
  refine splitGap ?_ step359299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359300⟩, step359301⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359302⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183287 : Forces 13 101 12 [1,3,0,0,7,5,11,9,10,0,2,6] [] Required := by
  refine advance 4 6 ?_ step271040
  decide +kernel

theorem step183288 : Forces 13 101 12 [1,3,0,0,7,5,0,9,10,11,2,6] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step115424 : Forces 13 101 11 [1,3,0,0,7,5,0,9,10,0,2,6] [] Required := by
  refine splitGap ?_ step183284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183285⟩, step183286⟩, True.intro⟩, True.intro⟩, step183287⟩, True.intro⟩, True.intro⟩, step183288⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115425 : Forces 13 101 11 [1,3,0,0,7,5,0,9,0,10,2,6] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step62619 : Forces 13 101 10 [1,3,0,0,7,5,0,9,0,0,2,6] [] Required := by
  refine splitGap ?_ step115420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115421⟩, step115422⟩, True.intro⟩, True.intro⟩, step115423⟩, True.intro⟩, step115424⟩, step115425⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115426 : Forces 13 101 11 [1,3,0,0,7,5,0,0,9,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step115427 : Forces 13 101 11 [1,3,10,0,7,5,0,0,9,0,2,6] [] Required := by
  refine priced 10005 [(556,p 0x19314932992730839478c41862083102),(555,p 0x16a5113c73982108),(1667,p 0x5a9444739c2108),(555,p 0x529444739c2108),(1667,p 0x2239ce)] ?_
  decide +kernel

theorem step183289 : Forces 13 101 12 [1,3,0,10,7,5,0,0,9,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step183290 : Forces 13 101 12 [1,3,11,10,7,5,0,0,9,0,2,6] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step359303 : Forces 13 101 14 [1,3,0,10,7,5,11,0,9,0,2,6] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step359304 : Forces 13 101 14 [1,3,13,10,7,5,11,0,9,0,2,6] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step359305 : Forces 13 101 14 [1,3,0,10,7,5,11,13,9,0,2,6] [] Required := by
  refine collision 3 6 7 9 22 ?_
  decide +kernel

theorem step359306 : Forces 13 101 14 [1,3,0,10,7,5,11,0,9,13,2,6] [] Required := by
  refine collision 3 6 8 10 22 ?_
  decide +kernel

theorem step271041 : Forces 13 101 13 [1,3,0,10,7,5,11,0,9,0,2,6] [] Required := by
  refine splitGap ?_ step359303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359304⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359305⟩, True.intro⟩, step359306⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183291 : Forces 13 101 12 [1,3,0,10,7,5,11,0,9,0,2,6] [] Required := by
  refine advance 4 6 ?_ step271041
  decide +kernel

theorem step183292 : Forces 13 101 12 [1,3,0,10,7,5,0,11,9,0,2,6] [] Required := by
  refine priced 9997 [(625,p 0xc98a48c520b92730939441c834618830c2),(208,p 0xc98a48c520992730839439c834618830c2),(1250,p 0x5294)] ?_
  decide +kernel

theorem step183293 : Forces 13 101 12 [1,3,0,10,7,5,0,0,9,11,2,6] [] Required := by
  refine collision 3 6 8 11 22 ?_
  decide +kernel

theorem step115428 : Forces 13 101 11 [1,3,0,10,7,5,0,0,9,0,2,6] [] Required := by
  refine splitGap ?_ step183289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183290⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183291⟩, step183292⟩, True.intro⟩, step183293⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183294 : Forces 13 101 12 [1,3,0,0,7,5,10,0,9,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step183295 : Forces 13 101 12 [1,3,11,0,7,5,10,0,9,0,2,6] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step359307 : Forces 13 101 14 [1,3,0,11,7,5,10,0,9,0,2,6] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step359308 : Forces 13 101 14 [1,3,13,11,7,5,10,0,9,0,2,6] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step359309 : Forces 13 101 14 [1,3,0,11,7,5,10,13,9,0,2,6] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step359310 : Forces 13 101 14 [1,3,0,11,7,5,10,0,9,13,2,6] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step271042 : Forces 13 101 13 [1,3,0,11,7,5,10,0,9,0,2,6] [] Required := by
  refine splitGap ?_ step359307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359308⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359309⟩, True.intro⟩, step359310⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183296 : Forces 13 101 12 [1,3,0,11,7,5,10,0,9,0,2,6] [] Required := by
  refine advance 4 6 ?_ step271042
  decide +kernel

theorem step359311 : Forces 13 101 14 [1,3,0,0,7,5,10,11,9,0,2,6] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step409263 : Forces 13 101 15 [1,3,13,0,7,5,10,11,9,0,2,6] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step409264 : Forces 13 101 15 [1,3,13,14,7,5,10,11,9,0,2,6] [] Required := by
  refine collision 1 4 6 9 30 ?_
  decide +kernel

theorem step409265 : Forces 13 101 15 [1,3,13,0,7,5,10,11,9,14,2,6] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step359312 : Forces 13 101 14 [1,3,13,0,7,5,10,11,9,0,2,6] [] Required := by
  refine splitGap ?_ step409263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step409264⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409265⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step359313 : Forces 13 101 14 [1,3,0,13,7,5,10,11,9,0,2,6] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step359314 : Forces 13 101 14 [1,3,0,0,7,5,10,11,9,13,2,6] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step271043 : Forces 13 101 13 [1,3,0,0,7,5,10,11,9,0,2,6] [] Required := by
  refine splitGap ?_ step359311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359312⟩, step359313⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359314⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183297 : Forces 13 101 12 [1,3,0,0,7,5,10,11,9,0,2,6] [] Required := by
  refine advance 4 6 ?_ step271043
  decide +kernel

theorem step183298 : Forces 13 101 12 [1,3,0,0,7,5,10,0,9,11,2,6] [] Required := by
  refine collision 4 7 8 11 22 ?_
  decide +kernel

theorem step115429 : Forces 13 101 11 [1,3,0,0,7,5,10,0,9,0,2,6] [] Required := by
  refine splitGap ?_ step183294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183295⟩, step183296⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183297⟩, True.intro⟩, step183298⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183299 : Forces 13 101 12 [1,3,0,0,7,5,0,10,9,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step183300 : Forces 13 101 12 [1,3,11,0,7,5,0,10,9,0,2,6] [] Required := by
  refine priced 9998 [(588,p 0xc98a48c520992730939478c41862083102),(1765,p 0x5a943c73982108),(588,p 0x16a50739c2108)] ?_
  decide +kernel

theorem step183301 : Forces 13 101 12 [1,3,0,11,7,5,0,10,9,0,2,6] [] Required := by
  refine priced 9997 [(625,p 0xc98a48c520b92730939441c834618830c2),(208,p 0xc98a48c520992730839439c834618830c2),(1250,p 0x5294)] ?_
  decide +kernel

theorem step359315 : Forces 13 101 14 [1,3,0,0,7,5,11,10,9,0,2,6] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step359316 : Forces 13 101 14 [1,3,13,0,7,5,11,10,9,0,2,6] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step359317 : Forces 13 101 14 [1,3,0,13,7,5,11,10,9,0,2,6] [] Required := by
  refine priced 12 [(1,p 0x19314918a40b51c528c34618830c2)] ?_
  decide +kernel

theorem step359318 : Forces 13 101 14 [1,3,0,0,7,5,11,10,9,13,2,6] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step271044 : Forces 13 101 13 [1,3,0,0,7,5,11,10,9,0,2,6] [] Required := by
  refine splitGap ?_ step359315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359316⟩, step359317⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359318⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183302 : Forces 13 101 12 [1,3,0,0,7,5,11,10,9,0,2,6] [] Required := by
  refine advance 4 6 ?_ step271044
  decide +kernel

theorem step183303 : Forces 13 101 12 [1,3,0,0,7,5,0,10,9,11,2,6] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step115430 : Forces 13 101 11 [1,3,0,0,7,5,0,10,9,0,2,6] [] Required := by
  refine splitGap ?_ step183299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183300⟩, step183301⟩, True.intro⟩, True.intro⟩, step183302⟩, True.intro⟩, True.intro⟩, step183303⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115431 : Forces 13 101 11 [1,3,0,0,7,5,0,0,9,10,2,6] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step62620 : Forces 13 101 10 [1,3,0,0,7,5,0,0,9,0,2,6] [] Required := by
  refine splitGap ?_ step115426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115427⟩, step115428⟩, True.intro⟩, True.intro⟩, step115429⟩, step115430⟩, True.intro⟩, step115431⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62621 : Forces 13 101 10 [1,3,0,0,7,5,0,0,0,9,2,6] [] Required := by
  refine priced 10001 [(1667,p 0x174d11ce60e728d1c318818c2),(1666,p 0x2688e738b1c318818c2),(1667,p 0x1344739c2108)] ?_
  decide +kernel

theorem step29434 : Forces 13 101 9 [1,3,0,0,7,5,0,0,0,0,2,6] [] Required := by
  refine splitGap ?_ step62615 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62616⟩, step62617⟩, True.intro⟩, True.intro⟩, step62618⟩, step62619⟩, step62620⟩, step62621⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13527 : Forces 13 101 8 [1,3,0,0,7,5,0,0,0,0,2,6] [] Required := by
  refine advance 10 12 ?_ step29434
  decide +kernel

theorem step62622 : Forces 13 101 10 [1,3,0,0,0,5,7,0,0,0,2,6] [9] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c44f2c518828c2),(1,p 0x6594c941c420c3cd24418820c2),(1,p 0x329a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step62623 : Forces 13 101 10 [1,3,9,0,0,5,7,0,0,0,2,6] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step115432 : Forces 13 101 11 [1,3,0,9,0,5,7,0,0,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step115433 : Forces 13 101 11 [1,3,10,9,0,5,7,0,0,0,2,6] [] Required := by
  refine priced 3 [(1,p 0x194d321071a2948)] ?_
  decide +kernel

theorem step115434 : Forces 13 101 11 [1,3,0,9,10,5,7,0,0,0,2,6] [] Required := by
  refine priced 9995 [(123,p 0x1965931071683094144a083c718838c2),(618,p 0xcb29928388418420a24418820c2),(123,p 0x6594c941c420c24418820c2),(617,p 0x6574c941c420c24418820c2),(371,p 0xba64210)] ?_
  decide +kernel

theorem step183304 : Forces 13 101 12 [1,3,0,9,0,5,7,10,0,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step183305 : Forces 13 101 12 [1,3,11,9,0,5,7,10,0,0,2,6] [] Required := by
  refine priced 3 [(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step359319 : Forces 13 101 14 [1,3,0,9,11,5,7,10,0,0,2,6] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step359320 : Forces 13 101 14 [1,3,13,9,11,5,7,10,0,0,2,6] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step359321 : Forces 13 101 14 [1,3,0,9,11,5,7,10,13,0,2,6] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step409266 : Forces 13 101 15 [1,3,0,9,11,5,7,10,0,13,2,6] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step409267 : Forces 13 101 15 [1,3,14,9,11,5,7,10,0,13,2,6] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step450550 : Forces 13 101 19 [1,3,0,9,11,5,7,10,14,13,2,6] [18] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step450551 : Forces 13 101 19 [1,3,18,9,11,5,7,10,14,13,2,6] [] Required := by
  refine collision 1 3 9 12 21 ?_
  decide +kernel

theorem step449460 : Forces 13 101 18 [1,3,0,9,11,5,7,10,14,13,2,6] [] Required := by
  refine splitGap ?_ step450550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450551⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step445318 : Forces 13 101 17 [1,3,0,9,11,5,7,10,14,13,2,6] [] Required := by
  refine advance 6 8 ?_ step449460
  decide +kernel

theorem step434449 : Forces 13 101 16 [1,3,0,9,11,5,7,10,14,13,2,6] [] Required := by
  refine advance 4 6 ?_ step445318
  decide +kernel

theorem step409268 : Forces 13 101 15 [1,3,0,9,11,5,7,10,14,13,2,6] [] Required := by
  refine advance 9 11 ?_ step434449
  decide +kernel

theorem step359322 : Forces 13 101 14 [1,3,0,9,11,5,7,10,0,13,2,6] [] Required := by
  refine splitGap ?_ step409266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409267⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409268⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271045 : Forces 13 101 13 [1,3,0,9,11,5,7,10,0,0,2,6] [] Required := by
  refine splitGap ?_ step359319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359320⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359321⟩, step359322⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183306 : Forces 13 101 12 [1,3,0,9,11,5,7,10,0,0,2,6] [] Required := by
  refine advance 5 7 ?_ step271045
  decide +kernel

theorem step183307 : Forces 13 101 12 [1,3,0,9,0,5,7,10,11,0,2,6] [] Required := by
  refine priced 10002 [(833,p 0x326292294822394824418820c2),(834,p 0x192d491e314824418820c2)] ?_
  decide +kernel

theorem step409269 : Forces 13 101 15 [1,3,0,9,0,5,7,10,0,11,2,6] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step409270 : Forces 13 101 15 [1,3,14,9,0,5,7,10,0,11,2,6] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step409271 : Forces 13 101 15 [1,3,0,9,14,5,7,10,0,11,2,6] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step434450 : Forces 13 101 16 [1,3,0,9,0,5,7,10,14,11,2,6] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step434451 : Forces 13 101 16 [1,3,15,9,0,5,7,10,14,11,2,6] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step434452 : Forces 13 101 16 [1,3,0,9,15,5,7,10,14,11,2,6] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step409272 : Forces 13 101 15 [1,3,0,9,0,5,7,10,14,11,2,6] [] Required := by
  refine splitGap ?_ step434450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434451⟩, True.intro⟩, step434452⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step359323 : Forces 13 101 14 [1,3,0,9,0,5,7,10,0,11,2,6] [] Required := by
  refine splitGap ?_ step409269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409270⟩, True.intro⟩, step409271⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409272⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271046 : Forces 13 101 13 [1,3,0,9,0,5,7,10,0,11,2,6] [] Required := by
  refine advance 9 11 ?_ step359323
  decide +kernel

theorem step183308 : Forces 13 101 12 [1,3,0,9,0,5,7,10,0,11,2,6] [] Required := by
  refine advance 5 7 ?_ step271046
  decide +kernel

theorem step115435 : Forces 13 101 11 [1,3,0,9,0,5,7,10,0,0,2,6] [] Required := by
  refine splitGap ?_ step183304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183305⟩, True.intro⟩, step183306⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183307⟩, step183308⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115436 : Forces 13 101 11 [1,3,0,9,0,5,7,0,10,0,2,6] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step115437 : Forces 13 101 11 [1,3,0,9,0,5,7,0,0,10,2,6] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step62624 : Forces 13 101 10 [1,3,0,9,0,5,7,0,0,0,2,6] [] Required := by
  refine splitGap ?_ step115432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115433⟩, True.intro⟩, step115434⟩, True.intro⟩, True.intro⟩, step115435⟩, step115436⟩, step115437⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115438 : Forces 13 101 11 [1,3,0,0,9,5,7,0,0,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step115439 : Forces 13 101 11 [1,3,10,0,9,5,7,0,0,0,2,6] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step115440 : Forces 13 101 11 [1,3,0,10,9,5,7,0,0,0,2,6] [] Required := by
  refine priced 9995 [(123,p 0x1965931071683094144a083c718838c2),(618,p 0xcb29928388418420a24418820c2),(123,p 0x6594c941c420c24418820c2),(617,p 0x6574c941c420c24418820c2),(371,p 0xba64210)] ?_
  decide +kernel

theorem step115441 : Forces 13 101 11 [1,3,0,0,9,5,7,10,0,0,2,6] [] Required := by
  refine priced 10002 [(513,p 0x1964c4a05a4e252612929134618830c2),(256,p 0x32b92940d1c318818c2),(1026,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step183309 : Forces 13 101 12 [1,3,0,0,9,5,7,0,10,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step183310 : Forces 13 101 12 [1,3,11,0,9,5,7,0,10,0,2,6] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step359324 : Forces 13 101 14 [1,3,0,11,9,5,7,0,10,0,2,6] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step359325 : Forces 13 101 14 [1,3,13,11,9,5,7,0,10,0,2,6] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step359326 : Forces 13 101 14 [1,3,0,11,9,5,7,13,10,0,2,6] [] Required := by
  refine collision 3 5 6 8 20 ?_
  decide +kernel

theorem step359327 : Forces 13 101 14 [1,3,0,11,9,5,7,0,10,13,2,6] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step271047 : Forces 13 101 13 [1,3,0,11,9,5,7,0,10,0,2,6] [] Required := by
  refine splitGap ?_ step359324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359325⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359326⟩, True.intro⟩, step359327⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183311 : Forces 13 101 12 [1,3,0,11,9,5,7,0,10,0,2,6] [] Required := by
  refine advance 5 7 ?_ step271047
  decide +kernel

theorem step183312 : Forces 13 101 12 [1,3,0,0,9,5,7,11,10,0,2,6] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step183313 : Forces 13 101 12 [1,3,0,0,9,5,7,0,10,11,2,6] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step115442 : Forces 13 101 11 [1,3,0,0,9,5,7,0,10,0,2,6] [] Required := by
  refine splitGap ?_ step183309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183310⟩, step183311⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183312⟩, True.intro⟩, step183313⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115443 : Forces 13 101 11 [1,3,0,0,9,5,7,0,0,10,2,6] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step62625 : Forces 13 101 10 [1,3,0,0,9,5,7,0,0,0,2,6] [] Required := by
  refine splitGap ?_ step115438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115439⟩, step115440⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115441⟩, step115442⟩, step115443⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115444 : Forces 13 101 11 [1,3,0,0,0,5,7,9,0,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c44f2c518828c2),(1,p 0x196494a04a4e3cd24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step115445 : Forces 13 101 11 [1,3,10,0,0,5,7,9,0,0,2,6] [] Required := by
  refine priced 11 [(1,p 0xca64a5025271a58841842082102),(2,p 0x65325281a2908),(2,p 0x5532528162108)] ?_
  decide +kernel

theorem step183314 : Forces 13 101 12 [1,3,0,10,0,5,7,9,0,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step183315 : Forces 13 101 12 [1,3,11,10,0,5,7,9,0,0,2,6] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step183316 : Forces 13 101 12 [1,3,0,10,11,5,7,9,0,0,2,6] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step183317 : Forces 13 101 12 [1,3,0,10,0,5,7,9,11,0,2,6] [] Required := by
  refine priced 10002 [(833,p 0x326292294822394824418820c2),(834,p 0x192d491e314824418820c2)] ?_
  decide +kernel

theorem step409273 : Forces 13 101 15 [1,3,0,10,0,5,7,9,0,11,2,6] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step409274 : Forces 13 101 15 [1,3,14,10,0,5,7,9,0,11,2,6] [] Required := by
  refine priced 5 [(1,p 0x1725281e3148)] ?_
  decide +kernel

theorem step409275 : Forces 13 101 15 [1,3,0,10,14,5,7,9,0,11,2,6] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step434453 : Forces 13 101 16 [1,3,0,10,0,5,7,9,14,11,2,6] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step434454 : Forces 13 101 16 [1,3,15,10,0,5,7,9,14,11,2,6] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step434455 : Forces 13 101 16 [1,3,0,10,15,5,7,9,14,11,2,6] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step409276 : Forces 13 101 15 [1,3,0,10,0,5,7,9,14,11,2,6] [] Required := by
  refine splitGap ?_ step434453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434454⟩, True.intro⟩, step434455⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step359328 : Forces 13 101 14 [1,3,0,10,0,5,7,9,0,11,2,6] [] Required := by
  refine splitGap ?_ step409273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step409274⟩, True.intro⟩, step409275⟩, True.intro⟩, True.intro⟩, True.intro⟩, step409276⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step271048 : Forces 13 101 13 [1,3,0,10,0,5,7,9,0,11,2,6] [] Required := by
  refine advance 9 11 ?_ step359328
  decide +kernel

theorem step183318 : Forces 13 101 12 [1,3,0,10,0,5,7,9,0,11,2,6] [] Required := by
  refine advance 5 7 ?_ step271048
  decide +kernel

theorem step115446 : Forces 13 101 11 [1,3,0,10,0,5,7,9,0,0,2,6] [] Required := by
  refine splitGap ?_ step183314 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183315⟩, True.intro⟩, step183316⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183317⟩, step183318⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115447 : Forces 13 101 11 [1,3,0,0,10,5,7,9,0,0,2,6] [] Required := by
  refine priced 10000 [(3333,p 0x32992940b1c318818c2),(3334,p 0x94a42108)] ?_
  decide +kernel

theorem step115448 : Forces 13 101 11 [1,3,0,0,0,5,7,9,10,0,2,6] [] Required := by
  refine priced 9999 [(513,p 0x64c5245a9044f24418820c2),(256,p 0x32629244d24418820c2),(513,p 0x325a9244d24418820c2),(256,p 0x325a923cd24418820c2),(257,p 0x5a943491c318818c2)] ?_
  decide +kernel

theorem step115449 : Forces 13 101 11 [1,3,0,0,0,5,7,9,0,10,2,6] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step62626 : Forces 13 101 10 [1,3,0,0,0,5,7,9,0,0,2,6] [] Required := by
  refine splitGap ?_ step115444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115445⟩, step115446⟩, step115447⟩, True.intro⟩, True.intro⟩, True.intro⟩, step115448⟩, step115449⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115450 : Forces 13 101 11 [1,3,0,0,0,5,7,0,9,0,2,6] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step115451 : Forces 13 101 11 [1,3,10,0,0,5,7,0,9,0,2,6] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e21061e68841842082102),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step115452 : Forces 13 101 11 [1,3,0,10,0,5,7,0,9,0,2,6] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step183319 : Forces 13 101 12 [1,3,0,0,10,5,7,0,9,0,2,6] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step183320 : Forces 13 101 12 [1,3,11,0,10,5,7,0,9,0,2,6] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step359329 : Forces 13 101 14 [1,3,0,11,10,5,7,0,9,0,2,6] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step359330 : Forces 13 101 14 [1,3,13,11,10,5,7,0,9,0,2,6] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c)] ?_
  decide +kernel

theorem step359331 : Forces 13 101 14 [1,3,0,11,10,5,7,13,9,0,2,6] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step359332 : Forces 13 101 14 [1,3,0,11,10,5,7,0,9,13,2,6] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step271049 : Forces 13 101 13 [1,3,0,11,10,5,7,0,9,0,2,6] [] Required := by
  refine splitGap ?_ step359329 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359330⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359331⟩, True.intro⟩, step359332⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183321 : Forces 13 101 12 [1,3,0,11,10,5,7,0,9,0,2,6] [] Required := by
  refine advance 5 7 ?_ step271049
  decide +kernel

theorem step359333 : Forces 13 101 14 [1,3,0,0,10,5,7,11,9,0,2,6] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step359334 : Forces 13 101 14 [1,3,13,0,10,5,7,11,9,0,2,6] [] Required := by
  refine priced 10002 [(1429,p 0x64b52468841842082102),(1428,p 0xb5282108)] ?_
  decide +kernel

theorem step359335 : Forces 13 101 14 [1,3,0,13,10,5,7,11,9,0,2,6] [] Required := by
  refine collision 3 5 5 8 23 ?_
  decide +kernel

theorem step359336 : Forces 13 101 14 [1,3,0,0,10,5,7,11,9,13,2,6] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step271050 : Forces 13 101 13 [1,3,0,0,10,5,7,11,9,0,2,6] [] Required := by
  refine splitGap ?_ step359333 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step359334⟩, step359335⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step359336⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step183322 : Forces 13 101 12 [1,3,0,0,10,5,7,11,9,0,2,6] [] Required := by
  refine advance 5 7 ?_ step271050
  decide +kernel

theorem step183323 : Forces 13 101 12 [1,3,0,0,10,5,7,0,9,11,2,6] [] Required := by
  refine collision 4 7 8 11 22 ?_
  decide +kernel

theorem step115453 : Forces 13 101 11 [1,3,0,0,10,5,7,0,9,0,2,6] [] Required := by
  refine splitGap ?_ step183319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step183320⟩, step183321⟩, True.intro⟩, True.intro⟩, True.intro⟩, step183322⟩, True.intro⟩, step183323⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step115454 : Forces 13 101 11 [1,3,0,0,0,5,7,10,9,0,2,6] [] Required := by
  refine priced 9999 [(513,p 0x64c5245a9044f24418820c2),(256,p 0x32629244d24418820c2),(513,p 0x325a9244d24418820c2),(256,p 0x325a923cd24418820c2),(257,p 0x5a943491c318818c2)] ?_
  decide +kernel

theorem step115455 : Forces 13 101 11 [1,3,0,0,0,5,7,0,9,10,2,6] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step62627 : Forces 13 101 10 [1,3,0,0,0,5,7,0,9,0,2,6] [] Required := by
  refine splitGap ?_ step115450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step115451⟩, step115452⟩, step115453⟩, True.intro⟩, True.intro⟩, step115454⟩, True.intro⟩, step115455⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step62628 : Forces 13 101 10 [1,3,0,0,0,5,7,0,0,9,2,6] [] Required := by
  refine priced 10000 [(1000,p 0x194c941c420c3cd24418820c2),(333,p 0x174c841c420c3cd24418820c2),(667,p 0x174c841c420c3cb1c318818c2),(667,p 0x2108162108)] ?_
  decide +kernel

theorem step29435 : Forces 13 101 9 [1,3,0,0,0,5,7,0,0,0,2,6] [] Required := by
  refine splitGap ?_ step62622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step62623⟩, step62624⟩, step62625⟩, True.intro⟩, True.intro⟩, step62626⟩, step62627⟩, step62628⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13528 : Forces 13 101 8 [1,3,0,0,0,5,7,0,0,0,2,6] [] Required := by
  refine advance 10 12 ?_ step29435
  decide +kernel

end Pure13L101
