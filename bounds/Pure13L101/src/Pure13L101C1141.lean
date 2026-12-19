import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step135880 : Forces 13 101 11 [1,4,0,0,3,0,0,7,9,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step212681 : Forces 13 101 12 [1,4,10,0,3,0,0,7,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step212682 : Forces 13 101 12 [1,4,10,11,3,0,0,7,9,0,6,2] [] Required := by
  refine collision 1 3 3 5 14 ?_
  decide +kernel

theorem step212683 : Forces 13 101 12 [1,4,10,0,3,11,0,7,9,0,6,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step305408 : Forces 13 101 13 [1,4,10,0,3,0,11,7,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step305409 : Forces 13 101 13 [1,4,10,12,3,0,11,7,9,0,6,2] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step305410 : Forces 13 101 13 [1,4,10,0,3,12,11,7,9,0,6,2] [] Required := by
  refine collision 0 3 4 6 15 ?_
  decide +kernel

theorem step305411 : Forces 13 101 13 [1,4,10,0,3,0,11,7,9,12,6,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step212684 : Forces 13 101 12 [1,4,10,0,3,0,11,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step305408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step305409⟩, True.intro⟩, step305410⟩, True.intro⟩, True.intro⟩, True.intro⟩, step305411⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212685 : Forces 13 101 12 [1,4,10,0,3,0,0,7,9,11,6,2] [] Required := by
  refine priced 2 [(1,p 0x113463142908)] ?_
  decide +kernel

theorem step135881 : Forces 13 101 11 [1,4,10,0,3,0,0,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step212681 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step212682⟩, True.intro⟩, step212683⟩, step212684⟩, True.intro⟩, True.intro⟩, step212685⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212686 : Forces 13 101 12 [1,4,0,10,3,0,0,7,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step212687 : Forces 13 101 12 [1,4,11,10,3,0,0,7,9,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step305412 : Forces 13 101 13 [1,4,0,10,3,11,0,7,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step305413 : Forces 13 101 13 [1,4,12,10,3,11,0,7,9,0,6,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step305414 : Forces 13 101 13 [1,4,0,10,3,11,12,7,9,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step438787 : Forces 13 101 16 [1,4,0,10,3,11,0,7,9,12,6,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step438788 : Forces 13 101 16 [1,4,15,10,3,11,0,7,9,12,6,2] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step438789 : Forces 13 101 16 [1,4,0,10,3,11,15,7,9,12,6,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step419034 : Forces 13 101 15 [1,4,0,10,3,11,0,7,9,12,6,2] [] Required := by
  refine splitGap ?_ step438787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step438788⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438789⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378400 : Forces 13 101 14 [1,4,0,10,3,11,0,7,9,12,6,2] [] Required := by
  refine advance 4 6 ?_ step419034
  decide +kernel

theorem step305415 : Forces 13 101 13 [1,4,0,10,3,11,0,7,9,12,6,2] [] Required := by
  refine advance 3 5 ?_ step378400
  decide +kernel

theorem step212688 : Forces 13 101 12 [1,4,0,10,3,11,0,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step305412 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305413⟩, True.intro⟩, True.intro⟩, True.intro⟩, step305414⟩, True.intro⟩, True.intro⟩, step305415⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305416 : Forces 13 101 13 [1,4,0,10,3,0,11,7,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step305417 : Forces 13 101 13 [1,4,12,10,3,0,11,7,9,0,6,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step305418 : Forces 13 101 13 [1,4,0,10,3,12,11,7,9,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step305419 : Forces 13 101 13 [1,4,0,10,3,0,11,7,9,12,6,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step212689 : Forces 13 101 12 [1,4,0,10,3,0,11,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step305416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305417⟩, True.intro⟩, True.intro⟩, step305418⟩, True.intro⟩, True.intro⟩, True.intro⟩, step305419⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305420 : Forces 13 101 13 [1,4,0,10,3,0,0,7,9,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step305421 : Forces 13 101 13 [1,4,12,10,3,0,0,7,9,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step419035 : Forces 13 101 15 [1,4,0,10,3,12,0,7,9,11,6,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step419036 : Forces 13 101 15 [1,4,14,10,3,12,0,7,9,11,6,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step419037 : Forces 13 101 15 [1,4,0,10,3,12,14,7,9,11,6,2] [] Required := by
  refine collision 5 7 8 11 26 ?_
  decide +kernel

theorem step378401 : Forces 13 101 14 [1,4,0,10,3,12,0,7,9,11,6,2] [] Required := by
  refine splitGap ?_ step419035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419036⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419037⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305422 : Forces 13 101 13 [1,4,0,10,3,12,0,7,9,11,6,2] [] Required := by
  refine advance 3 5 ?_ step378401
  decide +kernel

theorem step305423 : Forces 13 101 13 [1,4,0,10,3,0,12,7,9,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step212690 : Forces 13 101 12 [1,4,0,10,3,0,0,7,9,11,6,2] [] Required := by
  refine splitGap ?_ step305420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305421⟩, True.intro⟩, True.intro⟩, step305422⟩, step305423⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135882 : Forces 13 101 11 [1,4,0,10,3,0,0,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step212686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212687⟩, True.intro⟩, True.intro⟩, step212688⟩, step212689⟩, True.intro⟩, True.intro⟩, step212690⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212691 : Forces 13 101 12 [1,4,0,0,3,10,0,7,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step212692 : Forces 13 101 12 [1,4,11,0,3,10,0,7,9,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step305424 : Forces 13 101 13 [1,4,0,11,3,10,0,7,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step305425 : Forces 13 101 13 [1,4,12,11,3,10,0,7,9,0,6,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step305426 : Forces 13 101 13 [1,4,0,11,3,10,12,7,9,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step438790 : Forces 13 101 16 [1,4,0,11,3,10,0,7,9,12,6,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step438791 : Forces 13 101 16 [1,4,15,11,3,10,0,7,9,12,6,2] [] Required := by
  refine collision 0 3 9 12 20 ?_
  decide +kernel

theorem step438792 : Forces 13 101 16 [1,4,0,11,3,10,15,7,9,12,6,2] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step419038 : Forces 13 101 15 [1,4,0,11,3,10,0,7,9,12,6,2] [] Required := by
  refine splitGap ?_ step438790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step438791⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438792⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378402 : Forces 13 101 14 [1,4,0,11,3,10,0,7,9,12,6,2] [] Required := by
  refine advance 3 5 ?_ step419038
  decide +kernel

theorem step305427 : Forces 13 101 13 [1,4,0,11,3,10,0,7,9,12,6,2] [] Required := by
  refine advance 4 6 ?_ step378402
  decide +kernel

theorem step212693 : Forces 13 101 12 [1,4,0,11,3,10,0,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step305424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305425⟩, True.intro⟩, True.intro⟩, True.intro⟩, step305426⟩, True.intro⟩, True.intro⟩, step305427⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305428 : Forces 13 101 13 [1,4,0,0,3,10,11,7,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step305429 : Forces 13 101 13 [1,4,12,0,3,10,11,7,9,0,6,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step305430 : Forces 13 101 13 [1,4,0,12,3,10,11,7,9,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step305431 : Forces 13 101 13 [1,4,0,0,3,10,11,7,9,12,6,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step212694 : Forces 13 101 12 [1,4,0,0,3,10,11,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step305428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305429⟩, step305430⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step305431⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305432 : Forces 13 101 13 [1,4,0,0,3,10,0,7,9,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step305433 : Forces 13 101 13 [1,4,12,0,3,10,0,7,9,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step419039 : Forces 13 101 15 [1,4,0,12,3,10,0,7,9,11,6,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step419040 : Forces 13 101 15 [1,4,14,12,3,10,0,7,9,11,6,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step419041 : Forces 13 101 15 [1,4,0,12,3,10,14,7,9,11,6,2] [] Required := by
  refine collision 4 7 7 10 27 ?_
  decide +kernel

theorem step378403 : Forces 13 101 14 [1,4,0,12,3,10,0,7,9,11,6,2] [] Required := by
  refine splitGap ?_ step419039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419040⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419041⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305434 : Forces 13 101 13 [1,4,0,12,3,10,0,7,9,11,6,2] [] Required := by
  refine advance 4 6 ?_ step378403
  decide +kernel

theorem step305435 : Forces 13 101 13 [1,4,0,0,3,10,12,7,9,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step212695 : Forces 13 101 12 [1,4,0,0,3,10,0,7,9,11,6,2] [] Required := by
  refine splitGap ?_ step305432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305433⟩, step305434⟩, True.intro⟩, True.intro⟩, step305435⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135883 : Forces 13 101 11 [1,4,0,0,3,10,0,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step212691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212692⟩, step212693⟩, True.intro⟩, True.intro⟩, step212694⟩, True.intro⟩, True.intro⟩, step212695⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212696 : Forces 13 101 12 [1,4,0,0,3,0,10,7,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step212697 : Forces 13 101 12 [1,4,11,0,3,0,10,7,9,0,6,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step305436 : Forces 13 101 13 [1,4,0,11,3,0,10,7,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step305437 : Forces 13 101 13 [1,4,12,11,3,0,10,7,9,0,6,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step305438 : Forces 13 101 13 [1,4,0,11,3,12,10,7,9,0,6,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step378404 : Forces 13 101 14 [1,4,0,11,3,0,10,7,9,12,6,2] [13] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step378405 : Forces 13 101 14 [1,4,13,11,3,0,10,7,9,12,6,2] [] Required := by
  refine collision 0 3 9 11 18 ?_
  decide +kernel

theorem step378406 : Forces 13 101 14 [1,4,0,11,3,13,10,7,9,12,6,2] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step305439 : Forces 13 101 13 [1,4,0,11,3,0,10,7,9,12,6,2] [] Required := by
  refine splitGap ?_ step378404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378405⟩, True.intro⟩, True.intro⟩, step378406⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212698 : Forces 13 101 12 [1,4,0,11,3,0,10,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step305436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305437⟩, True.intro⟩, True.intro⟩, step305438⟩, True.intro⟩, True.intro⟩, True.intro⟩, step305439⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305440 : Forces 13 101 13 [1,4,0,0,3,11,10,7,9,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step305441 : Forces 13 101 13 [1,4,12,0,3,11,10,7,9,0,6,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step305442 : Forces 13 101 13 [1,4,0,12,3,11,10,7,9,0,6,2] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step305443 : Forces 13 101 13 [1,4,0,0,3,11,10,7,9,12,6,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step212699 : Forces 13 101 12 [1,4,0,0,3,11,10,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step305440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305441⟩, step305442⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step305443⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212700 : Forces 13 101 12 [1,4,0,0,3,0,10,7,9,11,6,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step135884 : Forces 13 101 11 [1,4,0,0,3,0,10,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step212696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212697⟩, step212698⟩, True.intro⟩, step212699⟩, True.intro⟩, True.intro⟩, True.intro⟩, step212700⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135885 : Forces 13 101 11 [1,4,0,0,3,0,0,7,9,10,6,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step75862 : Forces 13 101 10 [1,4,0,0,3,0,0,7,9,0,6,2] [] Required := by
  refine splitGap ?_ step135880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135881⟩, step135882⟩, True.intro⟩, step135883⟩, step135884⟩, True.intro⟩, True.intro⟩, step135885⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135886 : Forces 13 101 11 [1,4,0,0,3,0,0,7,0,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step135887 : Forces 13 101 11 [1,4,10,0,3,0,0,7,0,9,6,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step212701 : Forces 13 101 12 [1,4,0,10,3,0,0,7,0,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step212702 : Forces 13 101 12 [1,4,11,10,3,0,0,7,0,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step305444 : Forces 13 101 13 [1,4,0,10,3,11,0,7,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step305445 : Forces 13 101 13 [1,4,12,10,3,11,0,7,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step446816 : Forces 13 101 17 [1,4,0,10,3,11,12,7,0,9,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step446817 : Forces 13 101 17 [1,4,16,10,3,11,12,7,0,9,6,2] [] Required := by
  refine collision 1 4 5 8 30 ?_
  decide +kernel

theorem step446818 : Forces 13 101 17 [1,4,0,10,3,11,12,7,16,9,6,2] [] Required := by
  refine collision 4 8 8 12 33 ?_
  decide +kernel

theorem step438793 : Forces 13 101 16 [1,4,0,10,3,11,12,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step446816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step446817⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446818⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419042 : Forces 13 101 15 [1,4,0,10,3,11,12,7,0,9,6,2] [] Required := by
  refine advance 9 11 ?_ step438793
  decide +kernel

theorem step378407 : Forces 13 101 14 [1,4,0,10,3,11,12,7,0,9,6,2] [] Required := by
  refine advance 4 6 ?_ step419042
  decide +kernel

theorem step305446 : Forces 13 101 13 [1,4,0,10,3,11,12,7,0,9,6,2] [] Required := by
  refine advance 3 5 ?_ step378407
  decide +kernel

theorem step446819 : Forces 13 101 17 [1,4,0,10,3,11,0,7,12,9,6,2] [16] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step446820 : Forces 13 101 17 [1,4,16,10,3,11,0,7,12,9,6,2] [] Required := by
  refine collision 2 5 8 12 29 ?_
  decide +kernel

theorem step446821 : Forces 13 101 17 [1,4,0,10,3,11,16,7,12,9,6,2] [] Required := by
  refine collision 5 7 8 11 27 ?_
  decide +kernel

theorem step438794 : Forces 13 101 16 [1,4,0,10,3,11,0,7,12,9,6,2] [] Required := by
  refine splitGap ?_ step446819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step446820⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446821⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419043 : Forces 13 101 15 [1,4,0,10,3,11,0,7,12,9,6,2] [] Required := by
  refine advance 9 11 ?_ step438794
  decide +kernel

theorem step378408 : Forces 13 101 14 [1,4,0,10,3,11,0,7,12,9,6,2] [] Required := by
  refine advance 4 6 ?_ step419043
  decide +kernel

theorem step305447 : Forces 13 101 13 [1,4,0,10,3,11,0,7,12,9,6,2] [] Required := by
  refine advance 3 5 ?_ step378408
  decide +kernel

theorem step212703 : Forces 13 101 12 [1,4,0,10,3,11,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step305444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305445⟩, True.intro⟩, True.intro⟩, True.intro⟩, step305446⟩, True.intro⟩, step305447⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305448 : Forces 13 101 13 [1,4,0,10,3,0,11,7,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step305449 : Forces 13 101 13 [1,4,12,10,3,0,11,7,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step305450 : Forces 13 101 13 [1,4,0,10,3,12,11,7,0,9,6,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step419044 : Forces 13 101 15 [1,4,0,10,3,0,11,7,12,9,6,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step419045 : Forces 13 101 15 [1,4,14,10,3,0,11,7,12,9,6,2] [] Required := by
  refine collision 0 4 8 12 29 ?_
  decide +kernel

theorem step419046 : Forces 13 101 15 [1,4,0,10,3,14,11,7,12,9,6,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step378409 : Forces 13 101 14 [1,4,0,10,3,0,11,7,12,9,6,2] [] Required := by
  refine splitGap ?_ step419044 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419045⟩, True.intro⟩, True.intro⟩, step419046⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305451 : Forces 13 101 13 [1,4,0,10,3,0,11,7,12,9,6,2] [] Required := by
  refine advance 3 5 ?_ step378409
  decide +kernel

theorem step212704 : Forces 13 101 12 [1,4,0,10,3,0,11,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step305448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305449⟩, True.intro⟩, True.intro⟩, step305450⟩, True.intro⟩, True.intro⟩, step305451⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305452 : Forces 13 101 13 [1,4,0,10,3,0,0,7,11,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step305453 : Forces 13 101 13 [1,4,12,10,3,0,0,7,11,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step305454 : Forces 13 101 13 [1,4,0,10,3,12,0,7,11,9,6,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step419047 : Forces 13 101 15 [1,4,0,10,3,0,12,7,11,9,6,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step419048 : Forces 13 101 15 [1,4,14,10,3,0,12,7,11,9,6,2] [] Required := by
  refine collision 1 4 8 12 28 ?_
  decide +kernel

theorem step419049 : Forces 13 101 15 [1,4,0,10,3,14,12,7,11,9,6,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step378410 : Forces 13 101 14 [1,4,0,10,3,0,12,7,11,9,6,2] [] Required := by
  refine splitGap ?_ step419047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419048⟩, True.intro⟩, True.intro⟩, step419049⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305455 : Forces 13 101 13 [1,4,0,10,3,0,12,7,11,9,6,2] [] Required := by
  refine advance 3 5 ?_ step378410
  decide +kernel

theorem step212705 : Forces 13 101 12 [1,4,0,10,3,0,0,7,11,9,6,2] [] Required := by
  refine splitGap ?_ step305452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305453⟩, True.intro⟩, True.intro⟩, step305454⟩, step305455⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135888 : Forces 13 101 11 [1,4,0,10,3,0,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step212701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212702⟩, True.intro⟩, True.intro⟩, step212703⟩, step212704⟩, True.intro⟩, step212705⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212706 : Forces 13 101 12 [1,4,0,0,3,10,0,7,0,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step212707 : Forces 13 101 12 [1,4,11,0,3,10,0,7,0,9,6,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step305456 : Forces 13 101 13 [1,4,0,11,3,10,0,7,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step305457 : Forces 13 101 13 [1,4,12,11,3,10,0,7,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step446822 : Forces 13 101 17 [1,4,0,11,3,10,12,7,0,9,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step446823 : Forces 13 101 17 [1,4,16,11,3,10,12,7,0,9,6,2] [] Required := by
  refine collision 0 4 4 8 32 ?_
  decide +kernel

theorem step446824 : Forces 13 101 17 [1,4,0,11,3,10,12,7,16,9,6,2] [] Required := by
  refine collision 4 7 8 10 25 ?_
  decide +kernel

theorem step438795 : Forces 13 101 16 [1,4,0,11,3,10,12,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step446822 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step446823⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446824⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419050 : Forces 13 101 15 [1,4,0,11,3,10,12,7,0,9,6,2] [] Required := by
  refine advance 9 11 ?_ step438795
  decide +kernel

theorem step378411 : Forces 13 101 14 [1,4,0,11,3,10,12,7,0,9,6,2] [] Required := by
  refine advance 3 5 ?_ step419050
  decide +kernel

theorem step305458 : Forces 13 101 13 [1,4,0,11,3,10,12,7,0,9,6,2] [] Required := by
  refine advance 4 6 ?_ step378411
  decide +kernel

theorem step446825 : Forces 13 101 17 [1,4,0,11,3,10,0,7,12,9,6,2] [16] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step446826 : Forces 13 101 17 [1,4,16,11,3,10,0,7,12,9,6,2] [] Required := by
  refine collision 2 4 8 11 27 ?_
  decide +kernel

theorem step446827 : Forces 13 101 17 [1,4,0,11,3,10,16,7,12,9,6,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step438796 : Forces 13 101 16 [1,4,0,11,3,10,0,7,12,9,6,2] [] Required := by
  refine splitGap ?_ step446825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step446826⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446827⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419051 : Forces 13 101 15 [1,4,0,11,3,10,0,7,12,9,6,2] [] Required := by
  refine advance 9 11 ?_ step438796
  decide +kernel

theorem step378412 : Forces 13 101 14 [1,4,0,11,3,10,0,7,12,9,6,2] [] Required := by
  refine advance 3 5 ?_ step419051
  decide +kernel

theorem step305459 : Forces 13 101 13 [1,4,0,11,3,10,0,7,12,9,6,2] [] Required := by
  refine advance 4 6 ?_ step378412
  decide +kernel

theorem step212708 : Forces 13 101 12 [1,4,0,11,3,10,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step305456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305457⟩, True.intro⟩, True.intro⟩, True.intro⟩, step305458⟩, True.intro⟩, step305459⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305460 : Forces 13 101 13 [1,4,0,0,3,10,11,7,0,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step305461 : Forces 13 101 13 [1,4,12,0,3,10,11,7,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step305462 : Forces 13 101 13 [1,4,0,12,3,10,11,7,0,9,6,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step305463 : Forces 13 101 13 [1,4,0,0,3,10,11,7,12,9,6,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step212709 : Forces 13 101 12 [1,4,0,0,3,10,11,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step305460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305461⟩, step305462⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step305463⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305464 : Forces 13 101 13 [1,4,0,0,3,10,0,7,11,9,6,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step305465 : Forces 13 101 13 [1,4,12,0,3,10,0,7,11,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step305466 : Forces 13 101 13 [1,4,0,12,3,10,0,7,11,9,6,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step419052 : Forces 13 101 15 [1,4,0,0,3,10,12,7,11,9,6,2] [14] Required := by
  refine priced 18 [(1,p 0xf2c518828c2),(1,p 0xd24418820c2),(1,p 0xb1c318818c2)] ?_
  decide +kernel

theorem step419053 : Forces 13 101 15 [1,4,14,0,3,10,12,7,11,9,6,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step419054 : Forces 13 101 15 [1,4,0,14,3,10,12,7,11,9,6,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step378413 : Forces 13 101 14 [1,4,0,0,3,10,12,7,11,9,6,2] [] Required := by
  refine splitGap ?_ step419052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419053⟩, step419054⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305467 : Forces 13 101 13 [1,4,0,0,3,10,12,7,11,9,6,2] [] Required := by
  refine advance 4 6 ?_ step378413
  decide +kernel

theorem step212710 : Forces 13 101 12 [1,4,0,0,3,10,0,7,11,9,6,2] [] Required := by
  refine splitGap ?_ step305464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step305465⟩, step305466⟩, True.intro⟩, True.intro⟩, step305467⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135889 : Forces 13 101 11 [1,4,0,0,3,10,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step212706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212707⟩, step212708⟩, True.intro⟩, True.intro⟩, step212709⟩, True.intro⟩, step212710⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135890 : Forces 13 101 11 [1,4,0,0,3,0,10,7,0,9,6,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step135891 : Forces 13 101 11 [1,4,0,0,3,0,0,7,10,9,6,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step75863 : Forces 13 101 10 [1,4,0,0,3,0,0,7,0,9,6,2] [] Required := by
  refine splitGap ?_ step135886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135887⟩, step135888⟩, True.intro⟩, step135889⟩, step135890⟩, True.intro⟩, step135891⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75864 : Forces 13 101 10 [1,4,0,0,3,0,0,0,7,0,6,2] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca6990628f2c518828c2),(1,p 0x64c5249a688e628d24418820c2),(1,p 0xc5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step135892 : Forces 13 101 11 [1,4,9,0,3,0,0,0,7,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831478a41852082902),(1,p 0x3262924d344731468841842082102),(1,p 0x62944d13c63142908)] ?_
  decide +kernel

theorem step135893 : Forces 13 101 11 [1,4,9,10,3,0,0,0,7,0,6,2] [] Required := by
  refine collision 1 3 3 5 13 ?_
  decide +kernel

theorem step135894 : Forces 13 101 11 [1,4,9,0,3,10,0,0,7,0,6,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step212711 : Forces 13 101 12 [1,4,9,0,3,0,10,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step212712 : Forces 13 101 12 [1,4,9,11,3,0,10,0,7,0,6,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step212713 : Forces 13 101 12 [1,4,9,0,3,11,10,0,7,0,6,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step305468 : Forces 13 101 13 [1,4,9,0,3,0,10,11,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step305469 : Forces 13 101 13 [1,4,9,12,3,0,10,11,7,0,6,2] [] Required := by
  refine collision 1 5 6 9 28 ?_
  decide +kernel

theorem step446828 : Forces 13 101 17 [1,4,9,0,3,12,10,11,7,0,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step446829 : Forces 13 101 17 [1,4,9,16,3,12,10,11,7,0,6,2] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step446830 : Forces 13 101 17 [1,4,9,0,3,12,10,11,7,16,6,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step438797 : Forces 13 101 16 [1,4,9,0,3,12,10,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step446828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446829⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446830⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419055 : Forces 13 101 15 [1,4,9,0,3,12,10,11,7,0,6,2] [] Required := by
  refine advance 4 6 ?_ step438797
  decide +kernel

theorem step378414 : Forces 13 101 14 [1,4,9,0,3,12,10,11,7,0,6,2] [] Required := by
  refine advance 0 3 ?_ step419055
  decide +kernel

theorem step305470 : Forces 13 101 13 [1,4,9,0,3,12,10,11,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step378414
  decide +kernel

theorem step305471 : Forces 13 101 13 [1,4,9,0,3,0,10,11,7,12,6,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step212714 : Forces 13 101 12 [1,4,9,0,3,0,10,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step305468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step305469⟩, True.intro⟩, step305470⟩, True.intro⟩, True.intro⟩, True.intro⟩, step305471⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305472 : Forces 13 101 13 [1,4,9,0,3,0,10,0,7,11,6,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831478a41852082902),(1,p 0x264a0e44731468841842082102),(1,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step305473 : Forces 13 101 13 [1,4,9,12,3,0,10,0,7,11,6,2] [] Required := by
  refine collision 0 4 8 12 26 ?_
  decide +kernel

theorem step305474 : Forces 13 101 13 [1,4,9,0,3,12,10,0,7,11,6,2] [] Required := by
  refine priced 3 [(1,p 0x132107162106)] ?_
  decide +kernel

theorem step305475 : Forces 13 101 13 [1,4,9,0,3,0,10,12,7,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step212715 : Forces 13 101 12 [1,4,9,0,3,0,10,0,7,11,6,2] [] Required := by
  refine splitGap ?_ step305472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step305473⟩, True.intro⟩, step305474⟩, True.intro⟩, step305475⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135895 : Forces 13 101 11 [1,4,9,0,3,0,10,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step212711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step212712⟩, True.intro⟩, step212713⟩, True.intro⟩, step212714⟩, True.intro⟩, step212715⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212716 : Forces 13 101 12 [1,4,9,0,3,0,0,10,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831478a41852082902),(1,p 0xc98a49344731468841842082102),(1,p 0x18a5113c63142908)] ?_
  decide +kernel

theorem step212717 : Forces 13 101 12 [1,4,9,11,3,0,0,10,7,0,6,2] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step212718 : Forces 13 101 12 [1,4,9,0,3,11,0,10,7,0,6,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step305476 : Forces 13 101 13 [1,4,9,0,3,0,11,10,7,0,6,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step305477 : Forces 13 101 13 [1,4,9,12,3,0,11,10,7,0,6,2] [] Required := by
  refine collision 1 5 6 9 28 ?_
  decide +kernel

theorem step446831 : Forces 13 101 17 [1,4,9,0,3,12,11,10,7,0,6,2] [16] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step446832 : Forces 13 101 17 [1,4,9,16,3,12,11,10,7,0,6,2] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step446833 : Forces 13 101 17 [1,4,9,0,3,12,11,10,7,16,6,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step438798 : Forces 13 101 16 [1,4,9,0,3,12,11,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step446831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step446832⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step446833⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419056 : Forces 13 101 15 [1,4,9,0,3,12,11,10,7,0,6,2] [] Required := by
  refine advance 4 6 ?_ step438798
  decide +kernel

theorem step378415 : Forces 13 101 14 [1,4,9,0,3,12,11,10,7,0,6,2] [] Required := by
  refine advance 0 3 ?_ step419056
  decide +kernel

theorem step305478 : Forces 13 101 13 [1,4,9,0,3,12,11,10,7,0,6,2] [] Required := by
  refine advance 1 3 ?_ step378415
  decide +kernel

theorem step438799 : Forces 13 101 16 [1,4,9,0,3,0,11,10,7,12,6,2] [15] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step438800 : Forces 13 101 16 [1,4,9,15,3,0,11,10,7,12,6,2] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step438801 : Forces 13 101 16 [1,4,9,0,3,15,11,10,7,12,6,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step419057 : Forces 13 101 15 [1,4,9,0,3,0,11,10,7,12,6,2] [] Required := by
  refine splitGap ?_ step438799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step438800⟩, True.intro⟩, step438801⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378416 : Forces 13 101 14 [1,4,9,0,3,0,11,10,7,12,6,2] [] Required := by
  refine advance 0 3 ?_ step419057
  decide +kernel

theorem step305479 : Forces 13 101 13 [1,4,9,0,3,0,11,10,7,12,6,2] [] Required := by
  refine advance 1 3 ?_ step378416
  decide +kernel

theorem step212719 : Forces 13 101 12 [1,4,9,0,3,0,11,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step305476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step305477⟩, True.intro⟩, step305478⟩, True.intro⟩, True.intro⟩, True.intro⟩, step305479⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212720 : Forces 13 101 12 [1,4,9,0,3,0,0,10,7,11,6,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step135896 : Forces 13 101 11 [1,4,9,0,3,0,0,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step212716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step212717⟩, True.intro⟩, step212718⟩, step212719⟩, True.intro⟩, True.intro⟩, step212720⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135897 : Forces 13 101 11 [1,4,9,0,3,0,0,0,7,10,6,2] [] Required := by
  refine priced 9999 [(588,p 0x5533c731468a41852082902),(2353,p 0x4d13c63142908)] ?_
  decide +kernel

theorem step75865 : Forces 13 101 10 [1,4,9,0,3,0,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step135892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step135893⟩, True.intro⟩, step135894⟩, step135895⟩, step135896⟩, True.intro⟩, step135897⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135898 : Forces 13 101 11 [1,4,0,9,3,0,0,0,7,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step135899 : Forces 13 101 11 [1,4,10,9,3,0,0,0,7,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step212721 : Forces 13 101 12 [1,4,0,9,3,10,0,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step212722 : Forces 13 101 12 [1,4,11,9,3,10,0,0,7,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step419058 : Forces 13 101 15 [1,4,0,9,3,10,11,0,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step419059 : Forces 13 101 15 [1,4,14,9,3,10,11,0,7,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step419060 : Forces 13 101 15 [1,4,0,9,3,10,11,14,7,0,6,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step419061 : Forces 13 101 15 [1,4,0,9,3,10,11,0,7,14,6,2] [] Required := by
  refine collision 3 6 9 12 22 ?_
  decide +kernel

theorem step378417 : Forces 13 101 14 [1,4,0,9,3,10,11,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step419058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419059⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419060⟩, True.intro⟩, step419061⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305480 : Forces 13 101 13 [1,4,0,9,3,10,11,0,7,0,6,2] [] Required := by
  refine advance 4 6 ?_ step378417
  decide +kernel

theorem step212723 : Forces 13 101 12 [1,4,0,9,3,10,11,0,7,0,6,2] [] Required := by
  refine advance 3 5 ?_ step305480
  decide +kernel

theorem step419062 : Forces 13 101 15 [1,4,0,9,3,10,0,11,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step419063 : Forces 13 101 15 [1,4,14,9,3,10,0,11,7,0,6,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step438802 : Forces 13 101 16 [1,4,0,9,3,10,14,11,7,0,6,2] [15] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step438803 : Forces 13 101 16 [1,4,15,9,3,10,14,11,7,0,6,2] [] Required := by
  refine collision 0 5 6 9 32 ?_
  decide +kernel

theorem step438804 : Forces 13 101 16 [1,4,0,9,3,10,14,11,7,15,6,2] [] Required := by
  refine collision 3 6 8 10 22 ?_
  decide +kernel

theorem step419064 : Forces 13 101 15 [1,4,0,9,3,10,14,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step438802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step438803⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438804⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419065 : Forces 13 101 15 [1,4,0,9,3,10,0,11,7,14,6,2] [] Required := by
  refine collision 3 6 9 12 22 ?_
  decide +kernel

theorem step378418 : Forces 13 101 14 [1,4,0,9,3,10,0,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step419062 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419063⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419064⟩, True.intro⟩, True.intro⟩, step419065⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305481 : Forces 13 101 13 [1,4,0,9,3,10,0,11,7,0,6,2] [] Required := by
  refine advance 4 6 ?_ step378418
  decide +kernel

theorem step212724 : Forces 13 101 12 [1,4,0,9,3,10,0,11,7,0,6,2] [] Required := by
  refine advance 3 5 ?_ step305481
  decide +kernel

theorem step419066 : Forces 13 101 15 [1,4,0,9,3,10,0,0,7,11,6,2] [14] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step419067 : Forces 13 101 15 [1,4,14,9,3,10,0,0,7,11,6,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step419068 : Forces 13 101 15 [1,4,0,9,3,10,14,0,7,11,6,2] [] Required := by
  refine collision 5 7 8 11 24 ?_
  decide +kernel

theorem step438805 : Forces 13 101 16 [1,4,0,9,3,10,0,14,7,11,6,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step438806 : Forces 13 101 16 [1,4,15,9,3,10,0,14,7,11,6,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step446834 : Forces 13 101 17 [1,4,0,9,3,10,15,14,7,11,6,2] [16] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step446835 : Forces 13 101 17 [1,4,16,9,3,10,15,14,7,11,6,2] [] Required := by
  refine collision 2 6 7 11 38 ?_
  decide +kernel

theorem step438807 : Forces 13 101 16 [1,4,0,9,3,10,15,14,7,11,6,2] [] Required := by
  refine splitGap ?_ step446834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step446835⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step419069 : Forces 13 101 15 [1,4,0,9,3,10,0,14,7,11,6,2] [] Required := by
  refine splitGap ?_ step438805 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step438806⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438807⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378419 : Forces 13 101 14 [1,4,0,9,3,10,0,0,7,11,6,2] [] Required := by
  refine splitGap ?_ step419066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419067⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419068⟩, step419069⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305482 : Forces 13 101 13 [1,4,0,9,3,10,0,0,7,11,6,2] [] Required := by
  refine advance 4 6 ?_ step378419
  decide +kernel

theorem step212725 : Forces 13 101 12 [1,4,0,9,3,10,0,0,7,11,6,2] [] Required := by
  refine advance 3 5 ?_ step305482
  decide +kernel

theorem step135900 : Forces 13 101 11 [1,4,0,9,3,10,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step212721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212722⟩, True.intro⟩, True.intro⟩, True.intro⟩, step212723⟩, step212724⟩, True.intro⟩, step212725⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212726 : Forces 13 101 12 [1,4,0,9,3,0,10,0,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step212727 : Forces 13 101 12 [1,4,11,9,3,0,10,0,7,0,6,2] [] Required := by
  refine priced 10000 [(667,p 0x193149324a0e4c83143988),(666,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step378420 : Forces 13 101 14 [1,4,0,9,3,11,10,0,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step378421 : Forces 13 101 14 [1,4,13,9,3,11,10,0,7,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step378422 : Forces 13 101 14 [1,4,0,9,3,11,10,13,7,0,6,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step378423 : Forces 13 101 14 [1,4,0,9,3,11,10,0,7,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step305483 : Forces 13 101 13 [1,4,0,9,3,11,10,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step378420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378421⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step378422⟩, True.intro⟩, step378423⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212728 : Forces 13 101 12 [1,4,0,9,3,11,10,0,7,0,6,2] [] Required := by
  refine advance 3 5 ?_ step305483
  decide +kernel

theorem step378424 : Forces 13 101 14 [1,4,0,9,3,0,10,11,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step378425 : Forces 13 101 14 [1,4,13,9,3,0,10,11,7,0,6,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step419070 : Forces 13 101 15 [1,4,0,9,3,13,10,11,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step419071 : Forces 13 101 15 [1,4,14,9,3,13,10,11,7,0,6,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step419072 : Forces 13 101 15 [1,4,0,9,3,13,10,11,7,14,6,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step378426 : Forces 13 101 14 [1,4,0,9,3,13,10,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step419070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419071⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419072⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378427 : Forces 13 101 14 [1,4,0,9,3,0,10,11,7,13,6,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step305484 : Forces 13 101 13 [1,4,0,9,3,0,10,11,7,0,6,2] [] Required := by
  refine splitGap ?_ step378424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378425⟩, True.intro⟩, True.intro⟩, step378426⟩, True.intro⟩, True.intro⟩, True.intro⟩, step378427⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212729 : Forces 13 101 12 [1,4,0,9,3,0,10,11,7,0,6,2] [] Required := by
  refine advance 3 5 ?_ step305484
  decide +kernel

theorem step378428 : Forces 13 101 14 [1,4,0,9,3,0,10,0,7,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step378429 : Forces 13 101 14 [1,4,13,9,3,0,10,0,7,11,6,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step378430 : Forces 13 101 14 [1,4,0,9,3,13,10,0,7,11,6,2] [] Required := by
  refine collision 4 7 8 12 26 ?_
  decide +kernel

theorem step419073 : Forces 13 101 15 [1,4,0,9,3,0,10,13,7,11,6,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step419074 : Forces 13 101 15 [1,4,14,9,3,0,10,13,7,11,6,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step419075 : Forces 13 101 15 [1,4,0,9,3,14,10,13,7,11,6,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step378431 : Forces 13 101 14 [1,4,0,9,3,0,10,13,7,11,6,2] [] Required := by
  refine splitGap ?_ step419073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419074⟩, True.intro⟩, True.intro⟩, step419075⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305485 : Forces 13 101 13 [1,4,0,9,3,0,10,0,7,11,6,2] [] Required := by
  refine splitGap ?_ step378428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378429⟩, True.intro⟩, True.intro⟩, step378430⟩, True.intro⟩, step378431⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212730 : Forces 13 101 12 [1,4,0,9,3,0,10,0,7,11,6,2] [] Required := by
  refine advance 3 5 ?_ step305485
  decide +kernel

theorem step135901 : Forces 13 101 11 [1,4,0,9,3,0,10,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step212726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212727⟩, True.intro⟩, True.intro⟩, step212728⟩, True.intro⟩, step212729⟩, True.intro⟩, step212730⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212731 : Forces 13 101 12 [1,4,0,9,3,0,0,10,7,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step212732 : Forces 13 101 12 [1,4,11,9,3,0,0,10,7,0,6,2] [] Required := by
  refine priced 10003 [(714,p 0x32629229482689062863103186),(715,p 0x19314914a4134473143188)] ?_
  decide +kernel

theorem step378432 : Forces 13 101 14 [1,4,0,9,3,11,0,10,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step378433 : Forces 13 101 14 [1,4,13,9,3,11,0,10,7,0,6,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step378434 : Forces 13 101 14 [1,4,0,9,3,11,13,10,7,0,6,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step438808 : Forces 13 101 16 [1,4,0,9,3,11,0,10,7,13,6,2] [15] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step438809 : Forces 13 101 16 [1,4,15,9,3,11,0,10,7,13,6,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step438810 : Forces 13 101 16 [1,4,0,9,3,11,15,10,7,13,6,2] [] Required := by
  refine collision 5 7 8 11 26 ?_
  decide +kernel

theorem step419076 : Forces 13 101 15 [1,4,0,9,3,11,0,10,7,13,6,2] [] Required := by
  refine splitGap ?_ step438808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step438809⟩, True.intro⟩, True.intro⟩, True.intro⟩, step438810⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378435 : Forces 13 101 14 [1,4,0,9,3,11,0,10,7,13,6,2] [] Required := by
  refine advance 4 6 ?_ step419076
  decide +kernel

theorem step305486 : Forces 13 101 13 [1,4,0,9,3,11,0,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step378432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378433⟩, True.intro⟩, True.intro⟩, True.intro⟩, step378434⟩, True.intro⟩, True.intro⟩, step378435⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212733 : Forces 13 101 12 [1,4,0,9,3,11,0,10,7,0,6,2] [] Required := by
  refine advance 3 5 ?_ step305486
  decide +kernel

theorem step378436 : Forces 13 101 14 [1,4,0,9,3,0,11,10,7,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step378437 : Forces 13 101 14 [1,4,13,9,3,0,11,10,7,0,6,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step419077 : Forces 13 101 15 [1,4,0,9,3,13,11,10,7,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step419078 : Forces 13 101 15 [1,4,14,9,3,13,11,10,7,0,6,2] [] Required := by
  refine collision 0 4 6 9 28 ?_
  decide +kernel

theorem step419079 : Forces 13 101 15 [1,4,0,9,3,13,11,10,7,14,6,2] [] Required := by
  refine collision 4 7 8 11 27 ?_
  decide +kernel

theorem step378438 : Forces 13 101 14 [1,4,0,9,3,13,11,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step419077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419078⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step419079⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step378439 : Forces 13 101 14 [1,4,0,9,3,0,11,10,7,13,6,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step305487 : Forces 13 101 13 [1,4,0,9,3,0,11,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step378436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378437⟩, True.intro⟩, True.intro⟩, step378438⟩, True.intro⟩, True.intro⟩, True.intro⟩, step378439⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212734 : Forces 13 101 12 [1,4,0,9,3,0,11,10,7,0,6,2] [] Required := by
  refine advance 3 5 ?_ step305487
  decide +kernel

theorem step212735 : Forces 13 101 12 [1,4,0,9,3,0,0,10,7,11,6,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step135902 : Forces 13 101 11 [1,4,0,9,3,0,0,10,7,0,6,2] [] Required := by
  refine splitGap ?_ step212731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212732⟩, True.intro⟩, True.intro⟩, step212733⟩, step212734⟩, True.intro⟩, True.intro⟩, step212735⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212736 : Forces 13 101 12 [1,4,0,9,3,0,0,0,7,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0x6534c831439882c518828c2),(1,p 0x4d3447314318824418820c2),(1,p 0x2689e318a1c318818c2)] ?_
  decide +kernel

theorem step212737 : Forces 13 101 12 [1,4,11,9,3,0,0,0,7,10,6,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step212738 : Forces 13 101 12 [1,4,0,9,3,11,0,0,7,10,6,2] [] Required := by
  refine collision 3 6 8 11 23 ?_
  decide +kernel

theorem step378440 : Forces 13 101 14 [1,4,0,9,3,0,11,0,7,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step378441 : Forces 13 101 14 [1,4,13,9,3,0,11,0,7,10,6,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step378442 : Forces 13 101 14 [1,4,0,9,3,13,11,0,7,10,6,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step419080 : Forces 13 101 15 [1,4,0,9,3,0,11,13,7,10,6,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step419081 : Forces 13 101 15 [1,4,14,9,3,0,11,13,7,10,6,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step419082 : Forces 13 101 15 [1,4,0,9,3,14,11,13,7,10,6,2] [] Required := by
  refine collision 5 7 8 12 25 ?_
  decide +kernel

theorem step378443 : Forces 13 101 14 [1,4,0,9,3,0,11,13,7,10,6,2] [] Required := by
  refine splitGap ?_ step419080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step419081⟩, True.intro⟩, True.intro⟩, step419082⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step305488 : Forces 13 101 13 [1,4,0,9,3,0,11,0,7,10,6,2] [] Required := by
  refine splitGap ?_ step378440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step378441⟩, True.intro⟩, True.intro⟩, step378442⟩, True.intro⟩, step378443⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step212739 : Forces 13 101 12 [1,4,0,9,3,0,11,0,7,10,6,2] [] Required := by
  refine advance 3 5 ?_ step305488
  decide +kernel

theorem step212740 : Forces 13 101 12 [1,4,0,9,3,0,0,11,7,10,6,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step135903 : Forces 13 101 11 [1,4,0,9,3,0,0,0,7,10,6,2] [] Required := by
  refine splitGap ?_ step212736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step212737⟩, True.intro⟩, True.intro⟩, step212738⟩, step212739⟩, step212740⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step75866 : Forces 13 101 10 [1,4,0,9,3,0,0,0,7,0,6,2] [] Required := by
  refine splitGap ?_ step135898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135899⟩, True.intro⟩, True.intro⟩, step135900⟩, step135901⟩, step135902⟩, True.intro⟩, step135903⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
