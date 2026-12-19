import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step24622 : Forces 13 101 9 [1,2,0,0,0,0,6,0,0,7,5,4] [8] Required := by
  refine priced 18 [(1,p 0x32c92839344f2c518828c2),(1,p 0x3299283913cd24418820c2),(1,p 0x26990838f34b1c318818c2)] ?_
  decide +kernel

theorem step24623 : Forces 13 101 9 [1,2,8,0,0,0,6,0,0,7,5,4] [] Required := by
  refine priced 2 [(1,p 0x5484207962108),(1,p 0x2108162108)] ?_
  decide +kernel

theorem step106683 : Forces 13 101 11 [1,2,0,8,0,0,6,0,0,7,5,4] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step106684 : Forces 13 101 11 [1,2,10,8,0,0,6,0,0,7,5,4] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step172844 : Forces 13 101 12 [1,2,0,8,10,0,6,0,0,7,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step172845 : Forces 13 101 12 [1,2,11,8,10,0,6,0,0,7,5,4] [] Required := by
  refine priced 10 [(1,p 0x653250722398a),(1,p 0x553250722398a)] ?_
  decide +kernel

theorem step352260 : Forces 13 101 14 [1,2,0,8,10,11,6,0,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step352261 : Forces 13 101 14 [1,2,13,8,10,11,6,0,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step405458 : Forces 13 101 15 [1,2,0,8,10,11,6,13,0,7,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405459 : Forces 13 101 15 [1,2,14,8,10,11,6,13,0,7,5,4] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step405460 : Forces 13 101 15 [1,2,0,8,10,11,6,13,14,7,5,4] [] Required := by
  refine collision 5 8 8 12 30 ?_
  decide +kernel

theorem step352262 : Forces 13 101 14 [1,2,0,8,10,11,6,13,0,7,5,4] [] Required := by
  refine splitGap ?_ step405458 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405459⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405460⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352263 : Forces 13 101 14 [1,2,0,8,10,11,6,0,13,7,5,4] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step260847 : Forces 13 101 13 [1,2,0,8,10,11,6,0,0,7,5,4] [] Required := by
  refine splitGap ?_ step352260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352261⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352262⟩, step352263⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172846 : Forces 13 101 12 [1,2,0,8,10,11,6,0,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step260847
  decide +kernel

theorem step352264 : Forces 13 101 14 [1,2,0,8,10,0,6,11,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step352265 : Forces 13 101 14 [1,2,13,8,10,0,6,11,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step405461 : Forces 13 101 15 [1,2,0,8,10,13,6,11,0,7,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405462 : Forces 13 101 15 [1,2,14,8,10,13,6,11,0,7,5,4] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step405463 : Forces 13 101 15 [1,2,0,8,10,13,6,11,14,7,5,4] [] Required := by
  refine collision 5 8 8 12 30 ?_
  decide +kernel

theorem step352266 : Forces 13 101 14 [1,2,0,8,10,13,6,11,0,7,5,4] [] Required := by
  refine splitGap ?_ step405461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405462⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405463⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step405464 : Forces 13 101 15 [1,2,0,8,10,0,6,11,13,7,5,4] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step405465 : Forces 13 101 15 [1,2,14,8,10,0,6,11,13,7,5,4] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step405466 : Forces 13 101 15 [1,2,0,8,10,14,6,11,13,7,5,4] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step352267 : Forces 13 101 14 [1,2,0,8,10,0,6,11,13,7,5,4] [] Required := by
  refine splitGap ?_ step405464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405465⟩, True.intro⟩, True.intro⟩, step405466⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260848 : Forces 13 101 13 [1,2,0,8,10,0,6,11,0,7,5,4] [] Required := by
  refine splitGap ?_ step352264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352265⟩, True.intro⟩, True.intro⟩, step352266⟩, True.intro⟩, True.intro⟩, step352267⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172847 : Forces 13 101 12 [1,2,0,8,10,0,6,11,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step260848
  decide +kernel

theorem step172848 : Forces 13 101 12 [1,2,0,8,10,0,6,0,11,7,5,4] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step106685 : Forces 13 101 11 [1,2,0,8,10,0,6,0,0,7,5,4] [] Required := by
  refine splitGap ?_ step172844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172845⟩, True.intro⟩, True.intro⟩, step172846⟩, True.intro⟩, step172847⟩, step172848⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106686 : Forces 13 101 11 [1,2,0,8,0,10,6,0,0,7,5,4] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step106687 : Forces 13 101 11 [1,2,0,8,0,0,6,10,0,7,5,4] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step172849 : Forces 13 101 12 [1,2,0,8,0,0,6,0,10,7,5,4] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step172850 : Forces 13 101 12 [1,2,11,8,0,0,6,0,10,7,5,4] [] Required := by
  refine collision 0 4 8 11 22 ?_
  decide +kernel

theorem step352268 : Forces 13 101 14 [1,2,0,8,11,0,6,0,10,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step352269 : Forces 13 101 14 [1,2,13,8,11,0,6,0,10,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step352270 : Forces 13 101 14 [1,2,0,8,11,13,6,0,10,7,5,4] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step352271 : Forces 13 101 14 [1,2,0,8,11,0,6,13,10,7,5,4] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step260849 : Forces 13 101 13 [1,2,0,8,11,0,6,0,10,7,5,4] [] Required := by
  refine splitGap ?_ step352268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352269⟩, True.intro⟩, True.intro⟩, step352270⟩, True.intro⟩, step352271⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172851 : Forces 13 101 12 [1,2,0,8,11,0,6,0,10,7,5,4] [] Required := by
  refine advance 9 11 ?_ step260849
  decide +kernel

theorem step172852 : Forces 13 101 12 [1,2,0,8,0,11,6,0,10,7,5,4] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step172853 : Forces 13 101 12 [1,2,0,8,0,0,6,11,10,7,5,4] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step106688 : Forces 13 101 11 [1,2,0,8,0,0,6,0,10,7,5,4] [] Required := by
  refine splitGap ?_ step172849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172850⟩, True.intro⟩, step172851⟩, step172852⟩, True.intro⟩, step172853⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55031 : Forces 13 101 10 [1,2,0,8,0,0,6,0,0,7,5,4] [] Required := by
  refine splitGap ?_ step106683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106684⟩, True.intro⟩, step106685⟩, step106686⟩, True.intro⟩, step106687⟩, step106688⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24624 : Forces 13 101 9 [1,2,0,8,0,0,6,0,0,7,5,4] [] Required := by
  refine advance 10 12 ?_ step55031
  decide +kernel

theorem step106689 : Forces 13 101 11 [1,2,0,0,8,0,6,0,0,7,5,4] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step106690 : Forces 13 101 11 [1,2,10,0,8,0,6,0,0,7,5,4] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step172854 : Forces 13 101 12 [1,2,0,10,8,0,6,0,0,7,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step172855 : Forces 13 101 12 [1,2,11,10,8,0,6,0,0,7,5,4] [] Required := by
  refine priced 9999 [(588,p 0xcb2520e4483143988),(588,p 0xbaa420e4473143188),(589,p 0x55121071e318a)] ?_
  decide +kernel

theorem step352272 : Forces 13 101 14 [1,2,0,10,8,11,6,0,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step352273 : Forces 13 101 14 [1,2,13,10,8,11,6,0,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step352274 : Forces 13 101 14 [1,2,0,10,8,11,6,13,0,7,5,4] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step352275 : Forces 13 101 14 [1,2,0,10,8,11,6,0,13,7,5,4] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step260850 : Forces 13 101 13 [1,2,0,10,8,11,6,0,0,7,5,4] [] Required := by
  refine splitGap ?_ step352272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352273⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352274⟩, step352275⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172856 : Forces 13 101 12 [1,2,0,10,8,11,6,0,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step260850
  decide +kernel

theorem step352276 : Forces 13 101 14 [1,2,0,10,8,0,6,11,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step352277 : Forces 13 101 14 [1,2,13,10,8,0,6,11,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step405467 : Forces 13 101 15 [1,2,0,10,8,13,6,11,0,7,5,4] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step405468 : Forces 13 101 15 [1,2,14,10,8,13,6,11,0,7,5,4] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step405469 : Forces 13 101 15 [1,2,0,10,8,13,6,11,14,7,5,4] [] Required := by
  refine collision 5 8 8 12 30 ?_
  decide +kernel

theorem step352278 : Forces 13 101 14 [1,2,0,10,8,13,6,11,0,7,5,4] [] Required := by
  refine splitGap ?_ step405467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405468⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step405469⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step405470 : Forces 13 101 15 [1,2,0,10,8,0,6,11,13,7,5,4] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step405471 : Forces 13 101 15 [1,2,14,10,8,0,6,11,13,7,5,4] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step405472 : Forces 13 101 15 [1,2,0,10,8,14,6,11,13,7,5,4] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step352279 : Forces 13 101 14 [1,2,0,10,8,0,6,11,13,7,5,4] [] Required := by
  refine splitGap ?_ step405470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step405471⟩, True.intro⟩, True.intro⟩, step405472⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step260851 : Forces 13 101 13 [1,2,0,10,8,0,6,11,0,7,5,4] [] Required := by
  refine splitGap ?_ step352276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352277⟩, True.intro⟩, True.intro⟩, step352278⟩, True.intro⟩, True.intro⟩, step352279⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172857 : Forces 13 101 12 [1,2,0,10,8,0,6,11,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step260851
  decide +kernel

theorem step172858 : Forces 13 101 12 [1,2,0,10,8,0,6,0,11,7,5,4] [] Required := by
  refine collision 3 5 8 10 18 ?_
  decide +kernel

theorem step106691 : Forces 13 101 11 [1,2,0,10,8,0,6,0,0,7,5,4] [] Required := by
  refine splitGap ?_ step172854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172855⟩, True.intro⟩, True.intro⟩, step172856⟩, True.intro⟩, step172857⟩, step172858⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106692 : Forces 13 101 11 [1,2,0,0,8,10,6,0,0,7,5,4] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step106693 : Forces 13 101 11 [1,2,0,0,8,0,6,10,0,7,5,4] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step172859 : Forces 13 101 12 [1,2,0,0,8,0,6,0,10,7,5,4] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step172860 : Forces 13 101 12 [1,2,11,0,8,0,6,0,10,7,5,4] [] Required := by
  refine priced 10001 [(714,p 0x2a4a0e3c731458841842082102),(715,p 0x26420e3c731458841842082102),(1428,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step352280 : Forces 13 101 14 [1,2,0,11,8,0,6,0,10,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step352281 : Forces 13 101 14 [1,2,13,11,8,0,6,0,10,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step352282 : Forces 13 101 14 [1,2,0,11,8,13,6,0,10,7,5,4] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step352283 : Forces 13 101 14 [1,2,0,11,8,0,6,13,10,7,5,4] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step260852 : Forces 13 101 13 [1,2,0,11,8,0,6,0,10,7,5,4] [] Required := by
  refine splitGap ?_ step352280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352281⟩, True.intro⟩, True.intro⟩, step352282⟩, True.intro⟩, step352283⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172861 : Forces 13 101 12 [1,2,0,11,8,0,6,0,10,7,5,4] [] Required := by
  refine advance 9 11 ?_ step260852
  decide +kernel

theorem step172862 : Forces 13 101 12 [1,2,0,0,8,11,6,0,10,7,5,4] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step172863 : Forces 13 101 12 [1,2,0,0,8,0,6,11,10,7,5,4] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step106694 : Forces 13 101 11 [1,2,0,0,8,0,6,0,10,7,5,4] [] Required := by
  refine splitGap ?_ step172859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172860⟩, step172861⟩, True.intro⟩, step172862⟩, True.intro⟩, step172863⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55032 : Forces 13 101 10 [1,2,0,0,8,0,6,0,0,7,5,4] [] Required := by
  refine splitGap ?_ step106689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106690⟩, step106691⟩, True.intro⟩, step106692⟩, True.intro⟩, step106693⟩, step106694⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24625 : Forces 13 101 9 [1,2,0,0,8,0,6,0,0,7,5,4] [] Required := by
  refine advance 10 12 ?_ step55032
  decide +kernel

theorem step106695 : Forces 13 101 11 [1,2,0,0,0,8,6,0,0,7,5,4] [10] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c44f2c518828c2),(1,p 0x194c941c420c3cd24418820c2),(1,p 0x9a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step106696 : Forces 13 101 11 [1,2,10,0,0,8,6,0,0,7,5,4] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step172864 : Forces 13 101 12 [1,2,0,10,0,8,6,0,0,7,5,4] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step172865 : Forces 13 101 12 [1,2,11,10,0,8,6,0,0,7,5,4] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step352284 : Forces 13 101 14 [1,2,0,10,11,8,6,0,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step352285 : Forces 13 101 14 [1,2,13,10,11,8,6,0,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step352286 : Forces 13 101 14 [1,2,0,10,11,8,6,13,0,7,5,4] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step352287 : Forces 13 101 14 [1,2,0,10,11,8,6,0,13,7,5,4] [] Required := by
  refine collision 3 6 8 12 29 ?_
  decide +kernel

theorem step260853 : Forces 13 101 13 [1,2,0,10,11,8,6,0,0,7,5,4] [] Required := by
  refine splitGap ?_ step352284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352285⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352286⟩, step352287⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172866 : Forces 13 101 12 [1,2,0,10,11,8,6,0,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step260853
  decide +kernel

theorem step352288 : Forces 13 101 14 [1,2,0,10,0,8,6,11,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step352289 : Forces 13 101 14 [1,2,13,10,0,8,6,11,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step432778 : Forces 13 101 16 [1,2,0,10,13,8,6,11,0,7,5,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432779 : Forces 13 101 16 [1,2,15,10,13,8,6,11,0,7,5,4] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step432780 : Forces 13 101 16 [1,2,0,10,13,8,6,11,15,7,5,4] [] Required := by
  refine collision 3 6 8 12 31 ?_
  decide +kernel

theorem step405473 : Forces 13 101 15 [1,2,0,10,13,8,6,11,0,7,5,4] [] Required := by
  refine splitGap ?_ step432778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432779⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432780⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352290 : Forces 13 101 14 [1,2,0,10,13,8,6,11,0,7,5,4] [] Required := by
  refine advance 5 7 ?_ step405473
  decide +kernel

theorem step352291 : Forces 13 101 14 [1,2,0,10,0,8,6,11,13,7,5,4] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step260854 : Forces 13 101 13 [1,2,0,10,0,8,6,11,0,7,5,4] [] Required := by
  refine splitGap ?_ step352288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352289⟩, True.intro⟩, step352290⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352291⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172867 : Forces 13 101 12 [1,2,0,10,0,8,6,11,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step260854
  decide +kernel

theorem step352292 : Forces 13 101 14 [1,2,0,10,0,8,6,0,11,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step352293 : Forces 13 101 14 [1,2,13,10,0,8,6,0,11,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step352294 : Forces 13 101 14 [1,2,0,10,13,8,6,0,11,7,5,4] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step352295 : Forces 13 101 14 [1,2,0,10,0,8,6,13,11,7,5,4] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step260855 : Forces 13 101 13 [1,2,0,10,0,8,6,0,11,7,5,4] [] Required := by
  refine splitGap ?_ step352292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352293⟩, True.intro⟩, step352294⟩, True.intro⟩, True.intro⟩, step352295⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172868 : Forces 13 101 12 [1,2,0,10,0,8,6,0,11,7,5,4] [] Required := by
  refine advance 9 11 ?_ step260855
  decide +kernel

theorem step106697 : Forces 13 101 11 [1,2,0,10,0,8,6,0,0,7,5,4] [] Required := by
  refine splitGap ?_ step172864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172865⟩, True.intro⟩, step172866⟩, True.intro⟩, True.intro⟩, step172867⟩, step172868⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106698 : Forces 13 101 11 [1,2,0,0,10,8,6,0,0,7,5,4] [] Required := by
  refine priced 10000 [(3333,p 0x2a890838b1c318818c2),(3334,p 0x4c84202108)] ?_
  decide +kernel

theorem step106699 : Forces 13 101 11 [1,2,0,0,0,8,6,10,0,7,5,4] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step106700 : Forces 13 101 11 [1,2,0,0,0,8,6,0,10,7,5,4] [] Required := by
  refine priced 9 [(1,p 0x54941c420c3cd24418820c2),(1,p 0x26420e3cb1c318818c2)] ?_
  decide +kernel

theorem step55033 : Forces 13 101 10 [1,2,0,0,0,8,6,0,0,7,5,4] [] Required := by
  refine splitGap ?_ step106695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106696⟩, step106697⟩, step106698⟩, True.intro⟩, True.intro⟩, step106699⟩, step106700⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24626 : Forces 13 101 9 [1,2,0,0,0,8,6,0,0,7,5,4] [] Required := by
  refine advance 10 12 ?_ step55033
  decide +kernel

theorem step106701 : Forces 13 101 11 [1,2,0,0,0,0,6,8,0,7,5,4] [10] Required := by
  refine priced 18 [(1,p 0x19312812939344f2c518828c2),(1,p 0x1925281293913cd24418820c2),(1,p 0x992940f34b1c318818c2)] ?_
  decide +kernel

theorem step106702 : Forces 13 101 11 [1,2,10,0,0,0,6,8,0,7,5,4] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step172869 : Forces 13 101 12 [1,2,0,10,0,0,6,8,0,7,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step172870 : Forces 13 101 12 [1,2,11,10,0,0,6,8,0,7,5,4] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step352296 : Forces 13 101 14 [1,2,0,10,11,0,6,8,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step352297 : Forces 13 101 14 [1,2,13,10,11,0,6,8,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step432781 : Forces 13 101 16 [1,2,0,10,11,13,6,8,0,7,5,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432782 : Forces 13 101 16 [1,2,15,10,11,13,6,8,0,7,5,4] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step432783 : Forces 13 101 16 [1,2,0,10,11,13,6,8,15,7,5,4] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step405474 : Forces 13 101 15 [1,2,0,10,11,13,6,8,0,7,5,4] [] Required := by
  refine splitGap ?_ step432781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432782⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432783⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352298 : Forces 13 101 14 [1,2,0,10,11,13,6,8,0,7,5,4] [] Required := by
  refine advance 6 8 ?_ step405474
  decide +kernel

theorem step352299 : Forces 13 101 14 [1,2,0,10,11,0,6,8,13,7,5,4] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step260856 : Forces 13 101 13 [1,2,0,10,11,0,6,8,0,7,5,4] [] Required := by
  refine splitGap ?_ step352296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352297⟩, True.intro⟩, True.intro⟩, step352298⟩, True.intro⟩, True.intro⟩, step352299⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172871 : Forces 13 101 12 [1,2,0,10,11,0,6,8,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step260856
  decide +kernel

theorem step352300 : Forces 13 101 14 [1,2,0,10,0,11,6,8,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step352301 : Forces 13 101 14 [1,2,13,10,0,11,6,8,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step432784 : Forces 13 101 16 [1,2,0,10,13,11,6,8,0,7,5,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432785 : Forces 13 101 16 [1,2,15,10,13,11,6,8,0,7,5,4] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step432786 : Forces 13 101 16 [1,2,0,10,13,11,6,8,15,7,5,4] [] Required := by
  refine collision 4 7 7 10 30 ?_
  decide +kernel

theorem step405475 : Forces 13 101 15 [1,2,0,10,13,11,6,8,0,7,5,4] [] Required := by
  refine splitGap ?_ step432784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432785⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432786⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352302 : Forces 13 101 14 [1,2,0,10,13,11,6,8,0,7,5,4] [] Required := by
  refine advance 6 8 ?_ step405475
  decide +kernel

theorem step352303 : Forces 13 101 14 [1,2,0,10,0,11,6,8,13,7,5,4] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step260857 : Forces 13 101 13 [1,2,0,10,0,11,6,8,0,7,5,4] [] Required := by
  refine splitGap ?_ step352300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352301⟩, True.intro⟩, step352302⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352303⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172872 : Forces 13 101 12 [1,2,0,10,0,11,6,8,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step260857
  decide +kernel

theorem step172873 : Forces 13 101 12 [1,2,0,10,0,0,6,8,11,7,5,4] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step106703 : Forces 13 101 11 [1,2,0,10,0,0,6,8,0,7,5,4] [] Required := by
  refine splitGap ?_ step172869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172870⟩, True.intro⟩, step172871⟩, step172872⟩, True.intro⟩, True.intro⟩, step172873⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172874 : Forces 13 101 12 [1,2,0,0,10,0,6,8,0,7,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step172875 : Forces 13 101 12 [1,2,11,0,10,0,6,8,0,7,5,4] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step352304 : Forces 13 101 14 [1,2,0,11,10,0,6,8,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step352305 : Forces 13 101 14 [1,2,13,11,10,0,6,8,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step432787 : Forces 13 101 16 [1,2,0,11,10,13,6,8,0,7,5,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432788 : Forces 13 101 16 [1,2,15,11,10,13,6,8,0,7,5,4] [] Required := by
  refine collision 0 4 4 7 29 ?_
  decide +kernel

theorem step432789 : Forces 13 101 16 [1,2,0,11,10,13,6,8,15,7,5,4] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step405476 : Forces 13 101 15 [1,2,0,11,10,13,6,8,0,7,5,4] [] Required := by
  refine splitGap ?_ step432787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432788⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432789⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352306 : Forces 13 101 14 [1,2,0,11,10,13,6,8,0,7,5,4] [] Required := by
  refine advance 6 8 ?_ step405476
  decide +kernel

theorem step352307 : Forces 13 101 14 [1,2,0,11,10,0,6,8,13,7,5,4] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step260858 : Forces 13 101 13 [1,2,0,11,10,0,6,8,0,7,5,4] [] Required := by
  refine splitGap ?_ step352304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352305⟩, True.intro⟩, True.intro⟩, step352306⟩, True.intro⟩, True.intro⟩, step352307⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172876 : Forces 13 101 12 [1,2,0,11,10,0,6,8,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step260858
  decide +kernel

theorem step352308 : Forces 13 101 14 [1,2,0,0,10,11,6,8,0,7,5,4] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step352309 : Forces 13 101 14 [1,2,13,0,10,11,6,8,0,7,5,4] [] Required := by
  refine collision 0 3 9 12 16 ?_
  decide +kernel

theorem step432790 : Forces 13 101 16 [1,2,0,13,10,11,6,8,0,7,5,4] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step432791 : Forces 13 101 16 [1,2,15,13,10,11,6,8,0,7,5,4] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step432792 : Forces 13 101 16 [1,2,0,13,10,11,6,8,15,7,5,4] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step405477 : Forces 13 101 15 [1,2,0,13,10,11,6,8,0,7,5,4] [] Required := by
  refine splitGap ?_ step432790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432791⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432792⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step352310 : Forces 13 101 14 [1,2,0,13,10,11,6,8,0,7,5,4] [] Required := by
  refine advance 6 8 ?_ step405477
  decide +kernel

theorem step352311 : Forces 13 101 14 [1,2,0,0,10,11,6,8,13,7,5,4] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step260859 : Forces 13 101 13 [1,2,0,0,10,11,6,8,0,7,5,4] [] Required := by
  refine splitGap ?_ step352308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step352309⟩, step352310⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step352311⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step172877 : Forces 13 101 12 [1,2,0,0,10,11,6,8,0,7,5,4] [] Required := by
  refine advance 9 11 ?_ step260859
  decide +kernel

theorem step172878 : Forces 13 101 12 [1,2,0,0,10,0,6,8,11,7,5,4] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step106704 : Forces 13 101 11 [1,2,0,0,10,0,6,8,0,7,5,4] [] Required := by
  refine splitGap ?_ step172874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172875⟩, step172876⟩, True.intro⟩, step172877⟩, True.intro⟩, True.intro⟩, step172878⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step106705 : Forces 13 101 11 [1,2,0,0,0,10,6,8,0,7,5,4] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step106706 : Forces 13 101 11 [1,2,0,0,0,0,6,8,10,7,5,4] [] Required := by
  refine priced 18 [(1,p 0x1344f2c518828c2),(1,p 0x113cd24418820c2),(1,p 0xf34b1c318818c2)] ?_
  decide +kernel

theorem step55034 : Forces 13 101 10 [1,2,0,0,0,0,6,8,0,7,5,4] [] Required := by
  refine splitGap ?_ step106701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step106702⟩, step106703⟩, step106704⟩, step106705⟩, True.intro⟩, True.intro⟩, step106706⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24627 : Forces 13 101 9 [1,2,0,0,0,0,6,8,0,7,5,4] [] Required := by
  refine advance 10 12 ?_ step55034
  decide +kernel

theorem step24628 : Forces 13 101 9 [1,2,0,0,0,0,6,0,8,7,5,4] [] Required := by
  refine priced 3 [(1,p 0x990838f34b1c318818c2)] ?_
  decide +kernel

theorem step11068 : Forces 13 101 8 [1,2,0,0,0,0,6,0,0,7,5,4] [] Required := by
  refine splitGap ?_ step24622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24623⟩, step24624⟩, step24625⟩, step24626⟩, True.intro⟩, step24627⟩, step24628⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11069 : Forces 13 101 8 [1,2,0,0,0,0,0,6,0,0,5,4] [7] Required := by
  refine priced 18 [(1,p 0xcb262504d344f2c518828c2),(1,p 0xcb24a504d13cd24418820c2),(1,p 0xca64a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step11070 : Forces 13 101 8 [1,2,7,0,0,0,0,6,0,0,5,4] [] Required := by
  refine collision 1 3 10 12 9 ?_
  decide +kernel

end Pure13L101
