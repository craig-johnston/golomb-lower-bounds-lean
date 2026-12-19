import Pure15L137C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure15L137
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7650 : Forces 15 137 11 [1,6,0,9,0,0,0,0,4,0,0,8,3,2] [10] Required := by
  refine priced 58 [(4,p 0x1d74c524baa9a2394834518828c2),(2,p 0x1d5cb524aa689e314824418820c2),(2,p 0x5d529492689e314a1c318818c2)] ?_
  decide +kernel

theorem step7651 : Forces 15 137 11 [1,6,10,9,0,0,0,0,4,0,0,8,3,2] [] Required := by
  refine priced 10003 [(286,p 0xeba72925d34cf18a40c51862883142),(357,p 0xeae5a9255344f18a40a51852882942),(143,p 0x1d5cb524aa679a3148),(214,p 0x1d5cb524aa279a3148),(143,p 0x1d5cb524aa279a2948),(1000,p 0x5d529492689e314a),(143,p 0x5d529492689a294a)] ?_
  decide +kernel

theorem step7652 : Forces 15 137 11 [1,6,0,9,10,0,0,0,4,0,0,8,3,2] [] Required := by
  refine priced 73 [(1,p 0xeba72925d5549314418834618830c2),(1,p 0xeba72925d54c9314398834618830c2),(1,p 0xeba72925d54c9314398834518828c2),(5,p 0xeae5a9255344731431882c418820c2),(4,p 0x2ea94a4933c631818c6)] ?_
  decide +kernel

theorem step28414 : Forces 15 137 13 [1,6,0,9,0,10,0,0,4,0,0,8,3,2] [12] Required := by
  refine priced 58 [(4,p 0xeba62925d524e622394834518828c2),(2,p 0xeae5a9255320e61e314824418820c2),(2,p 0x2ea94a493447398314a1c318818c2)] ?_
  decide +kernel

theorem step28415 : Forces 15 137 13 [1,6,12,9,0,10,0,0,4,0,0,8,3,2] [] Required := by
  refine priced 20 [(3,p 0x1d5cb524aa639cc3462902946),(1,p 0xbaa52924d11ce61a2948),(1,p 0xbaa52924c739c314a)] ?_
  decide +kernel

theorem step28416 : Forces 15 137 13 [1,6,0,9,12,10,0,0,4,0,0,8,3,2] [] Required := by
  refine priced 10004 [(556,p 0x75d39492ea92730939439c834618830c2),(555,p 0x3ab94a4954c839839ca24418820c2),(556,p 0x294a2239ce)] ?_
  decide +kernel

theorem step38355 : Forces 15 137 15 [1,6,0,9,0,10,12,0,4,0,0,8,3,2] [14] Required := by
  refine priced 58 [(4,p 0x75d31492e520e250622394834518828c2),(2,p 0x7572d492a4a0e21061e314824418820c2),(2,p 0xbaa52924c841c314a1c318818c2)] ?_
  decide +kernel

theorem step38356 : Forces 15 137 15 [1,6,14,9,0,10,12,0,4,0,0,8,3,2] [] Required := by
  refine priced 6 [(1,p 0xeae5a9254941c420c3c62902946)] ?_
  decide +kernel

theorem step40292 : Forces 15 137 16 [1,6,0,9,14,10,12,0,4,0,0,8,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1d74c524b948389418420a34518828c2),(2,p 0xeae5a9254941c420c24418820c2),(2,p 0x5d5294926420e1c318818c2)] ?_
  decide +kernel

theorem step40293 : Forces 15 137 16 [1,6,15,9,14,10,12,0,4,0,0,8,3,2] [] Required := by
  refine collision 0 3 5 7 22 ?_
  decide +kernel

theorem step42010 : Forces 15 137 17 [1,6,0,9,14,10,12,15,4,0,0,8,3,2] [16] Required := by
  refine priced 58 [(4,p 0x3ae98a48b520528e34518828c2),(2,p 0x1d5cb524529024418820c2),(2,p 0xbaa52921c318818c2)] ?_
  decide +kernel

theorem step42011 : Forces 15 137 17 [1,6,16,9,14,10,12,15,4,0,0,8,3,2] [] Required := by
  refine collision 1 4 6 9 31 ?_
  decide +kernel

theorem step42449 : Forces 15 137 18 [1,6,0,9,14,10,12,15,4,16,0,8,3,2] [17] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad034518828c2),(2,p 0x74b5a85ad224418820c2),(2,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step42450 : Forces 15 137 18 [1,6,17,9,14,10,12,15,4,16,0,8,3,2] [] Required := by
  refine collision 0 5 6 10 47 ?_
  decide +kernel

theorem step42451 : Forces 15 137 18 [1,6,0,9,14,10,12,15,4,16,17,8,3,2] [] Required := by
  refine collision 5 9 9 12 41 ?_
  decide +kernel

theorem step42012 : Forces 15 137 17 [1,6,0,9,14,10,12,15,4,16,0,8,3,2] [] Required := by
  refine splitGap ?_ step42449 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42450⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42451⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42013 : Forces 15 137 17 [1,6,0,9,14,10,12,15,4,0,16,8,3,2] [] Required := by
  refine collision 6 8 10 13 27 ?_
  decide +kernel

theorem step40294 : Forces 15 137 16 [1,6,0,9,14,10,12,15,4,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step42010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42011⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42012⟩, step42013⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40295 : Forces 15 137 16 [1,6,0,9,14,10,12,0,4,15,0,8,3,2] [] Required := by
  refine priced 9997 [(833,p 0xe9cb50e5a4a948389418420a34518828c2),(1667,p 0x842018c6)] ?_
  decide +kernel

theorem step40296 : Forces 15 137 16 [1,6,0,9,14,10,12,0,4,0,15,8,3,2] [] Required := by
  refine collision 3 5 10 12 23 ?_
  decide +kernel

theorem step38357 : Forces 15 137 15 [1,6,0,9,14,10,12,0,4,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step40292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40293⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40294⟩, True.intro⟩, step40295⟩, step40296⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38358 : Forces 15 137 15 [1,6,0,9,0,10,12,14,4,0,0,8,3,2] [] Required := by
  refine priced 10002 [(1667,p 0xeae5a9229481e314824418820c2),(1666,p 0xa528294a)] ?_
  decide +kernel

theorem step38359 : Forces 15 137 15 [1,6,0,9,0,10,12,0,4,14,0,8,3,2] [] Required := by
  refine priced 50 [(2,p 0x3a72d439692e520e290622394834518828c2),(1,p 0x3a72d439692a520e25061e394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(8,p 0x10840529418c6)] ?_
  decide +kernel

theorem step38360 : Forces 15 137 15 [1,6,0,9,0,10,12,0,4,0,14,8,3,2] [] Required := by
  refine collision 5 7 10 12 22 ?_
  decide +kernel

theorem step35125 : Forces 15 137 14 [1,6,0,9,0,10,12,0,4,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step38355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38356⟩, True.intro⟩, step38357⟩, True.intro⟩, True.intro⟩, step38358⟩, True.intro⟩, step38359⟩, step38360⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28417 : Forces 15 137 13 [1,6,0,9,0,10,12,0,4,0,0,8,3,2] [] Required := by
  refine advance 11 14 ?_ step35125
  decide +kernel

theorem step28418 : Forces 15 137 13 [1,6,0,9,0,10,0,12,4,0,0,8,3,2] [] Required := by
  refine priced 1 [(1,p 0x17294a0e738529418c6)] ?_
  decide +kernel

theorem step28419 : Forces 15 137 13 [1,6,0,9,0,10,0,0,4,12,0,8,3,2] [] Required := by
  refine priced 10000 [(526,p 0x74e5a872d25d528e622394834618830c2),(527,p 0x74b5a85ad255320e61e314824418820c2),(526,p 0x88e738529418c6)] ?_
  decide +kernel

theorem step28420 : Forces 15 137 13 [1,6,0,9,0,10,0,0,4,0,12,8,3,2] [] Required := by
  refine priced 1000000 [(11905,p 0x3a72925d528e626394834618830c2),(23809,p 0x3a72925d528e626394834518828c2),(11905,p 0x3a72925d524e626394834518828c2),(47619,p 0x2e5a9255320e61e31482c418820c2),(11905,p 0x2e5a9255320e61e29482c418820c2),(11905,p 0x2a52924d31ce61a294824318818c2),(11904,p 0xa94a493447398314a1c318818c2)] ?_
  decide +kernel

theorem step16772 : Forces 15 137 12 [1,6,0,9,0,10,0,0,4,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step28414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28415⟩, True.intro⟩, step28416⟩, True.intro⟩, step28417⟩, step28418⟩, True.intro⟩, step28419⟩, step28420⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7653 : Forces 15 137 11 [1,6,0,9,0,10,0,0,4,0,0,8,3,2] [] Required := by
  refine advance 11 13 ?_ step16772
  decide +kernel

theorem step28421 : Forces 15 137 13 [1,6,0,9,0,0,10,0,4,0,0,8,3,2] [12] Required := by
  refine priced 58 [(4,p 0xeba62925ca41c9a2394834518828c2),(2,p 0xeae5a9254941c89e314824418820c2),(2,p 0x2ea94a49321071e314a1c318818c2)] ?_
  decide +kernel

theorem step28422 : Forces 15 137 13 [1,6,12,9,0,0,10,0,4,0,0,8,3,2] [] Required := by
  refine priced 5 [(1,p 0x1d5ca524a92838f3452902946)] ?_
  decide +kernel

theorem step38361 : Forces 15 137 15 [1,6,0,9,12,0,10,0,4,0,0,8,3,2] [14] Required := by
  refine priced 58 [(4,p 0x75d31492e520e4c8314398834518828c2),(2,p 0x7572d492a4a0e447314318824418820c2),(2,p 0x2ea94a49321071e318a1c318818c2)] ?_
  decide +kernel

theorem step38362 : Forces 15 137 15 [1,6,14,9,12,0,10,0,4,0,0,8,3,2] [] Required := by
  refine collision 0 3 3 5 21 ?_
  decide +kernel

theorem step40297 : Forces 15 137 16 [1,6,0,9,12,14,10,0,4,0,0,8,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1d74c524b948389418420a34518828c2),(2,p 0xeae5a9254941c420c24418820c2),(2,p 0x5d5294926420e1c318818c2)] ?_
  decide +kernel

theorem step40298 : Forces 15 137 16 [1,6,15,9,12,14,10,0,4,0,0,8,3,2] [] Required := by
  refine collision 2 4 5 7 24 ?_
  decide +kernel

theorem step42014 : Forces 15 137 17 [1,6,0,9,12,14,10,15,4,0,0,8,3,2] [16] Required := by
  refine priced 58 [(4,p 0x3ae98a48b520528e34518828c2),(2,p 0x1d5cb524529024418820c2),(2,p 0xbaa52921c318818c2)] ?_
  decide +kernel

theorem step42015 : Forces 15 137 17 [1,6,16,9,12,14,10,15,4,0,0,8,3,2] [] Required := by
  refine collision 2 4 6 8 25 ?_
  decide +kernel

theorem step42016 : Forces 15 137 17 [1,6,0,9,12,14,10,15,4,16,0,8,3,2] [] Required := by
  refine collision 3 6 7 10 35 ?_
  decide +kernel

theorem step42017 : Forces 15 137 17 [1,6,0,9,12,14,10,15,4,0,16,8,3,2] [] Required := by
  refine collision 6 9 10 14 29 ?_
  decide +kernel

theorem step40299 : Forces 15 137 16 [1,6,0,9,12,14,10,15,4,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step42014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42015⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42016⟩, step42017⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40300 : Forces 15 137 16 [1,6,0,9,12,14,10,0,4,15,0,8,3,2] [] Required := by
  refine priced 9997 [(833,p 0xe9cb50e5a4a948389418420a34518828c2),(1667,p 0x842018c6)] ?_
  decide +kernel

theorem step40301 : Forces 15 137 16 [1,6,0,9,12,14,10,0,4,0,15,8,3,2] [] Required := by
  refine collision 4 6 10 13 26 ?_
  decide +kernel

theorem step38363 : Forces 15 137 15 [1,6,0,9,12,14,10,0,4,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step40297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40298⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40299⟩, True.intro⟩, step40300⟩, step40301⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40302 : Forces 15 137 16 [1,6,0,9,12,0,10,14,4,0,0,8,3,2] [15] Required := by
  refine priced 58 [(4,p 0x3ae98a48b520528e4c8314398834518828c2),(2,p 0x1d5cb5245290447314318824418820c2),(2,p 0x5d529491e318a1c318818c2)] ?_
  decide +kernel

theorem step40303 : Forces 15 137 16 [1,6,15,9,12,0,10,14,4,0,0,8,3,2] [] Required := by
  refine collision 2 4 6 8 24 ?_
  decide +kernel

theorem step42018 : Forces 15 137 17 [1,6,0,9,12,15,10,14,4,0,0,8,3,2] [16] Required := by
  refine priced 58 [(4,p 0x3ae98a48b520528e34518828c2),(2,p 0x1d5cb524529024418820c2),(2,p 0xbaa52921c318818c2)] ?_
  decide +kernel

theorem step42019 : Forces 15 137 17 [1,6,16,9,12,15,10,14,4,0,0,8,3,2] [] Required := by
  refine collision 1 5 5 9 43 ?_
  decide +kernel

theorem step42452 : Forces 15 137 18 [1,6,0,9,12,15,10,14,4,16,0,8,3,2] [17] Required := by
  refine priced 58 [(4,p 0xe9cb50c5a45ad034518828c2),(2,p 0x74b5a85ad224418820c2),(2,p 0x5ad61c318818c2)] ?_
  decide +kernel

theorem step42453 : Forces 15 137 18 [1,6,17,9,12,15,10,14,4,16,0,8,3,2] [] Required := by
  refine collision 1 5 6 10 44 ?_
  decide +kernel

theorem step42454 : Forces 15 137 18 [1,6,0,9,12,15,10,14,4,16,17,8,3,2] [] Required := by
  refine collision 6 9 10 13 28 ?_
  decide +kernel

theorem step42020 : Forces 15 137 17 [1,6,0,9,12,15,10,14,4,16,0,8,3,2] [] Required := by
  refine splitGap ?_ step42452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42453⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42454⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step42021 : Forces 15 137 17 [1,6,0,9,12,15,10,14,4,0,16,8,3,2] [] Required := by
  refine collision 4 6 10 13 27 ?_
  decide +kernel

theorem step40304 : Forces 15 137 16 [1,6,0,9,12,15,10,14,4,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step42018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42019⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42020⟩, step42021⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40305 : Forces 15 137 16 [1,6,0,9,12,0,10,14,4,15,0,8,3,2] [] Required := by
  refine priced 9999 [(625,p 0xe9cb50e5a45ad04c9314398834518828c2),(937,p 0x316b1e318a24318818c2)] ?_
  decide +kernel

theorem step40306 : Forces 15 137 16 [1,6,0,9,12,0,10,14,4,0,15,8,3,2] [] Required := by
  refine collision 6 9 10 14 28 ?_
  decide +kernel

theorem step38364 : Forces 15 137 15 [1,6,0,9,12,0,10,14,4,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step40302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40303⟩, True.intro⟩, True.intro⟩, step40304⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40305⟩, step40306⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38365 : Forces 15 137 15 [1,6,0,9,12,0,10,0,4,14,0,8,3,2] [] Required := by
  refine priced 9997 [(833,p 0x3a72d439692a520e4c8314398834518828c2),(1250,p 0x12840631818c6),(417,p 0x631818c6)] ?_
  decide +kernel

theorem step38366 : Forces 15 137 15 [1,6,0,9,12,0,10,0,4,0,14,8,3,2] [] Required := by
  refine priced 1000000 [(11905,p 0x1d39492e520e549314398834618830c2),(23809,p 0x1d39492e520e549314398834518828c2),(11905,p 0x1d39492e520e4c9314398834518828c2),(47619,p 0x172d492a4a0e44731431882c418820c2),(11905,p 0xb96a495250722398a2c418820c2),(11905,p 0xa94a49325071e318a24318818c2),(11904,p 0xa94a49321071e318a1c318818c2)] ?_
  decide +kernel

theorem step35126 : Forces 15 137 14 [1,6,0,9,12,0,10,0,4,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step38361 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38362⟩, True.intro⟩, True.intro⟩, step38363⟩, True.intro⟩, step38364⟩, True.intro⟩, step38365⟩, step38366⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28423 : Forces 15 137 13 [1,6,0,9,12,0,10,0,4,0,0,8,3,2] [] Required := by
  refine advance 11 14 ?_ step35126
  decide +kernel

theorem step38367 : Forces 15 137 15 [1,6,0,9,0,12,10,0,4,0,0,8,3,2] [14] Required := by
  refine priced 58 [(4,p 0x75d31492e520e250622394834518828c2),(2,p 0x7572d492a4a0e21061e314824418820c2),(2,p 0xbaa52924c841c314a1c318818c2)] ?_
  decide +kernel

theorem step38368 : Forces 15 137 15 [1,6,14,9,0,12,10,0,4,0,0,8,3,2] [] Required := by
  refine priced 6 [(1,p 0xeae5a9254941c420c3c62902946)] ?_
  decide +kernel

theorem step40307 : Forces 15 137 16 [1,6,0,9,14,12,10,0,4,0,0,8,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1d74c524b948389418420a34518828c2),(2,p 0xeae5a9254941c420c24418820c2),(2,p 0x5d5294926420e1c318818c2)] ?_
  decide +kernel

theorem step40308 : Forces 15 137 16 [1,6,15,9,14,12,10,0,4,0,0,8,3,2] [] Required := by
  refine collision 0 3 5 7 22 ?_
  decide +kernel

theorem step42022 : Forces 15 137 17 [1,6,0,9,14,12,10,15,4,0,0,8,3,2] [16] Required := by
  refine priced 58 [(4,p 0x3ae98a48b520528e34518828c2),(2,p 0x1d5cb524529024418820c2),(2,p 0xbaa52921c318818c2)] ?_
  decide +kernel

theorem step42023 : Forces 15 137 17 [1,6,16,9,14,12,10,15,4,0,0,8,3,2] [] Required := by
  refine collision 2 4 6 8 25 ?_
  decide +kernel

theorem step42024 : Forces 15 137 17 [1,6,0,9,14,12,10,15,4,16,0,8,3,2] [] Required := by
  refine collision 3 6 7 10 35 ?_
  decide +kernel

theorem step42025 : Forces 15 137 17 [1,6,0,9,14,12,10,15,4,0,16,8,3,2] [] Required := by
  refine collision 6 9 10 14 29 ?_
  decide +kernel

theorem step40309 : Forces 15 137 16 [1,6,0,9,14,12,10,15,4,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step42022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42023⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42024⟩, step42025⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40310 : Forces 15 137 16 [1,6,0,9,14,12,10,0,4,15,0,8,3,2] [] Required := by
  refine priced 9997 [(833,p 0xe9cb50e5a4a948389418420a34518828c2),(1667,p 0x842018c6)] ?_
  decide +kernel

theorem step40311 : Forces 15 137 16 [1,6,0,9,14,12,10,0,4,0,15,8,3,2] [] Required := by
  refine collision 4 6 10 13 26 ?_
  decide +kernel

theorem step38369 : Forces 15 137 15 [1,6,0,9,14,12,10,0,4,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step40307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40308⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40309⟩, True.intro⟩, step40310⟩, step40311⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38370 : Forces 15 137 15 [1,6,0,9,0,12,10,14,4,0,0,8,3,2] [] Required := by
  refine priced 10002 [(1667,p 0xeae5a9229481e314824418820c2),(1666,p 0xa528294a)] ?_
  decide +kernel

theorem step38371 : Forces 15 137 15 [1,6,0,9,0,12,10,0,4,14,0,8,3,2] [] Required := by
  refine priced 50 [(2,p 0x3a72d439692e520e290622394834518828c2),(1,p 0x3a72d439692a520e25061e394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(8,p 0x10840529418c6)] ?_
  decide +kernel

theorem step38372 : Forces 15 137 15 [1,6,0,9,0,12,10,0,4,0,14,8,3,2] [] Required := by
  refine collision 5 7 10 12 22 ?_
  decide +kernel

theorem step35127 : Forces 15 137 14 [1,6,0,9,0,12,10,0,4,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step38367 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38368⟩, True.intro⟩, step38369⟩, True.intro⟩, True.intro⟩, step38370⟩, True.intro⟩, step38371⟩, step38372⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28424 : Forces 15 137 13 [1,6,0,9,0,12,10,0,4,0,0,8,3,2] [] Required := by
  refine advance 11 14 ?_ step35127
  decide +kernel

theorem step28425 : Forces 15 137 13 [1,6,0,9,0,0,10,12,4,0,0,8,3,2] [] Required := by
  refine priced 1 [(1,p 0x2e529434529418c6)] ?_
  decide +kernel

theorem step28426 : Forces 15 137 13 [1,6,0,9,0,0,10,0,4,12,0,8,3,2] [] Required := by
  refine priced 9999 [(417,p 0x74e5a872d25ca41c99e394834518828c2),(416,p 0x74e5a86ad254a41c99e39482c418820c2),(2917,p 0x421034529418c6)] ?_
  decide +kernel

theorem step28427 : Forces 15 137 13 [1,6,0,9,0,0,10,0,4,0,12,8,3,2] [] Required := by
  refine priced 1000000 [(11905,p 0x3a72925ca41caa6394834618830c2),(23809,p 0x3a72925ca41caa6394834518828c2),(11905,p 0x3a72925ca41c9a6394834518828c2),(47619,p 0x2e5a9254941c89e31482c418820c2),(11905,p 0x2e5a9254941c89e29482c418820c2),(11905,p 0x2a52924c941c79a294824318818c2),(11904,p 0xa94a49321071e314a1c318818c2)] ?_
  decide +kernel

theorem step16773 : Forces 15 137 12 [1,6,0,9,0,0,10,0,4,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step28421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28422⟩, True.intro⟩, step28423⟩, step28424⟩, True.intro⟩, step28425⟩, True.intro⟩, step28426⟩, step28427⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7654 : Forces 15 137 11 [1,6,0,9,0,0,10,0,4,0,0,8,3,2] [] Required := by
  refine advance 11 13 ?_ step16773
  decide +kernel

theorem step7655 : Forces 15 137 11 [1,6,0,9,0,0,0,10,4,0,0,8,3,2] [] Required := by
  refine priced 1 [(1,p 0xb94a50f34529418c6)] ?_
  decide +kernel

theorem step7656 : Forces 15 137 11 [1,6,0,9,0,0,0,0,4,10,0,8,3,2] [] Required := by
  refine priced 10002 [(455,p 0xe9cb50e5a4aaa99e394834618830c2),(454,p 0xe9cb50c5a4aaa99e39482c418820c2),(1364,p 0x4cf34529418c6)] ?_
  decide +kernel

theorem step7657 : Forces 15 137 11 [1,6,0,9,0,0,0,0,4,0,10,8,3,2] [] Required := by
  refine priced 1000000 [(11905,p 0x74e524baaaa6394834618830c2),(23809,p 0x74e524baaaa6394834518828c2),(11905,p 0x74e524baa9a6394834518828c2),(47619,p 0x5cb524aa689e31482c418820c2),(11905,p 0x5cb524aa689e29482c418820c2),(11905,p 0x54a5249a679a294824318818c2),(11904,p 0x1529492689e314a1c318818c2)] ?_
  decide +kernel

theorem step3116 : Forces 15 137 10 [1,6,0,9,0,0,0,0,4,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step7650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7651⟩, True.intro⟩, step7652⟩, step7653⟩, step7654⟩, step7655⟩, True.intro⟩, step7656⟩, step7657⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3117 : Forces 15 137 10 [1,6,0,0,9,0,0,0,4,0,0,8,3,2] [] Required := by
  refine priced 9999 [(588,p 0x1d74e524baa992628f34518828c2),(294,p 0x1d5ca524aa688e628d2c418820c2),(294,p 0x1954a5249a278c628b24318818c2),(295,p 0x1754a5249a278c628b1c318818c2)] ?_
  decide +kernel

theorem step7658 : Forces 15 137 11 [1,6,0,0,0,9,0,0,4,0,0,8,3,2] [10] Required := by
  refine priced 58 [(4,p 0x1d74c524baa49cc44f34518828c2),(2,p 0x1d5cb524aa641cc3cd24418820c2),(2,p 0x1754a5249a239cc3491c318818c2)] ?_
  decide +kernel

theorem step7659 : Forces 15 137 11 [1,6,10,0,0,9,0,0,4,0,0,8,3,2] [] Required := by
  refine priced 8 [(1,p 0xeb25a925531ce61e68a41842082102),(1,p 0xbaa52924d11ce61a2108)] ?_
  decide +kernel

theorem step28428 : Forces 15 137 13 [1,6,0,10,0,9,0,0,4,0,0,8,3,2] [12] Required := by
  refine priced 58 [(4,p 0xeba62925d524e622394834518828c2),(2,p 0xeae5a9255320e61e314824418820c2),(2,p 0x2ea94a493447398314a1c318818c2)] ?_
  decide +kernel

theorem step28429 : Forces 15 137 13 [1,6,12,10,0,9,0,0,4,0,0,8,3,2] [] Required := by
  refine priced 20 [(3,p 0x1d5cb524aa639cc3462902946),(1,p 0xbaa52924d11ce61a2948),(1,p 0xbaa52924c739c314a)] ?_
  decide +kernel

theorem step28430 : Forces 15 137 13 [1,6,0,10,12,9,0,0,4,0,0,8,3,2] [] Required := by
  refine priced 10004 [(556,p 0x75d39492ea92730939439c834618830c2),(555,p 0x3ab94a4954c839839ca24418820c2),(556,p 0x294a2239ce)] ?_
  decide +kernel

theorem step38373 : Forces 15 137 15 [1,6,0,10,0,9,12,0,4,0,0,8,3,2] [14] Required := by
  refine priced 58 [(4,p 0x75d31492e520e250622394834518828c2),(2,p 0x7572d492a4a0e21061e314824418820c2),(2,p 0xbaa52924c841c314a1c318818c2)] ?_
  decide +kernel

theorem step38374 : Forces 15 137 15 [1,6,14,10,0,9,12,0,4,0,0,8,3,2] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step40312 : Forces 15 137 16 [1,6,0,10,14,9,12,0,4,0,0,8,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1d74c524b948389418420a34518828c2),(2,p 0xeae5a9254941c420c24418820c2),(2,p 0x5d5294926420e1c318818c2)] ?_
  decide +kernel

theorem step40313 : Forces 15 137 16 [1,6,15,10,14,9,12,0,4,0,0,8,3,2] [] Required := by
  refine collision 1 3 5 7 21 ?_
  decide +kernel

theorem step42026 : Forces 15 137 17 [1,6,0,10,14,9,12,15,4,0,0,8,3,2] [16] Required := by
  refine priced 58 [(4,p 0x3ae98a48b520528e34518828c2),(2,p 0x1d5cb524529024418820c2),(2,p 0xbaa52921c318818c2)] ?_
  decide +kernel

theorem step42027 : Forces 15 137 17 [1,6,16,10,14,9,12,15,4,0,0,8,3,2] [] Required := by
  refine collision 2 5 5 9 40 ?_
  decide +kernel

theorem step42028 : Forces 15 137 17 [1,6,0,10,14,9,12,15,4,16,0,8,3,2] [] Required := by
  refine collision 4 7 7 10 35 ?_
  decide +kernel

theorem step42029 : Forces 15 137 17 [1,6,0,10,14,9,12,15,4,0,16,8,3,2] [] Required := by
  refine collision 6 8 10 13 27 ?_
  decide +kernel

theorem step40314 : Forces 15 137 16 [1,6,0,10,14,9,12,15,4,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step42026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step42027⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step42028⟩, step42029⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40315 : Forces 15 137 16 [1,6,0,10,14,9,12,0,4,15,0,8,3,2] [] Required := by
  refine priced 10003 [(741,p 0xe9cb50e5a4b94838a4184a0a34618830c2),(370,p 0xb5ac4a101c318818c2),(370,p 0x4210)] ?_
  decide +kernel

theorem step40316 : Forces 15 137 16 [1,6,0,10,14,9,12,0,4,0,15,8,3,2] [] Required := by
  refine collision 4 6 10 12 23 ?_
  decide +kernel

theorem step38375 : Forces 15 137 15 [1,6,0,10,14,9,12,0,4,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step40312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40313⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40314⟩, True.intro⟩, step40315⟩, step40316⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38376 : Forces 15 137 15 [1,6,0,10,0,9,12,14,4,0,0,8,3,2] [] Required := by
  refine priced 10003 [(323,p 0x3ae9ca48b520528e294626414834618830c2),(967,p 0xeae5a9229481e314824418820c2),(323,p 0xa94a48529418c6)] ?_
  decide +kernel

theorem step38377 : Forces 15 137 15 [1,6,0,10,0,9,12,0,4,14,0,8,3,2] [] Required := by
  refine priced 50 [(2,p 0x3a72d439692e520e290622394834518828c2),(1,p 0x3a72d439692a520e25061e394834518828c2),(2,p 0x3a5ad42d692a4a0e21061e314824418820c2),(8,p 0x10840529418c6)] ?_
  decide +kernel

theorem step38378 : Forces 15 137 15 [1,6,0,10,0,9,12,0,4,0,14,8,3,2] [] Required := by
  refine priced 10003 [(124,p 0x1d39492e520e25061e394834518828c2),(62,p 0x1d39492e520e25061e39482c418820c2),(125,p 0x1d39492a4a0e25061e39482c418820c2),(1242,p 0x172d492a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step35128 : Forces 15 137 14 [1,6,0,10,0,9,12,0,4,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step38373 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38374⟩, True.intro⟩, step38375⟩, True.intro⟩, True.intro⟩, step38376⟩, True.intro⟩, step38377⟩, step38378⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28431 : Forces 15 137 13 [1,6,0,10,0,9,12,0,4,0,0,8,3,2] [] Required := by
  refine advance 11 14 ?_ step35128
  decide +kernel

theorem step28432 : Forces 15 137 13 [1,6,0,10,0,9,0,12,4,0,0,8,3,2] [] Required := by
  refine priced 1 [(1,p 0x17294a0e738529418c6)] ?_
  decide +kernel

theorem step28433 : Forces 15 137 13 [1,6,0,10,0,9,0,0,4,12,0,8,3,2] [] Required := by
  refine priced 10000 [(526,p 0x74e5a872d25d528e622394834618830c2),(527,p 0x74b5a85ad255320e61e314824418820c2),(526,p 0x88e738529418c6)] ?_
  decide +kernel

theorem step28434 : Forces 15 137 13 [1,6,0,10,0,9,0,0,4,0,12,8,3,2] [] Required := by
  refine priced 1000000 [(11905,p 0x3a72925d528e626394834618830c2),(23809,p 0x3a72925d528e626394834518828c2),(11905,p 0x3a72925d524e626394834518828c2),(47619,p 0x2e5a9255320e61e31482c418820c2),(11905,p 0x2e5a9255320e61e29482c418820c2),(11905,p 0x2a52924d31ce61a294824318818c2),(11904,p 0xa94a493447398314a1c318818c2)] ?_
  decide +kernel

theorem step16774 : Forces 15 137 12 [1,6,0,10,0,9,0,0,4,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step28428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28429⟩, True.intro⟩, step28430⟩, True.intro⟩, step28431⟩, step28432⟩, True.intro⟩, step28433⟩, step28434⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7660 : Forces 15 137 11 [1,6,0,10,0,9,0,0,4,0,0,8,3,2] [] Required := by
  refine advance 11 13 ?_ step16774
  decide +kernel

theorem step7661 : Forces 15 137 11 [1,6,0,0,10,9,0,0,4,0,0,8,3,2] [] Required := by
  refine priced 9998 [(394,p 0xeba72925d528e612729134618830c2),(78,p 0xeba72925d528e612728f34618830c2),(79,p 0xeba72925d524e612728f34518828c2),(236,p 0xeaa52924d31ce60e728b1c318818c2),(945,p 0x65529492678e730b1c318818c2),(237,p 0x84202108)] ?_
  decide +kernel

theorem step28435 : Forces 15 137 13 [1,6,0,0,0,9,10,0,4,0,0,8,3,2] [12] Required := by
  refine priced 58 [(4,p 0xeba62925ca41c4a0c44f34518828c2),(2,p 0xeae5a9254941c420c3cd24418820c2),(2,p 0x5d5294926420e3491c318818c2)] ?_
  decide +kernel

theorem step28436 : Forces 15 137 13 [1,6,12,0,0,9,10,0,4,0,0,8,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step38379 : Forces 15 137 15 [1,6,0,12,0,9,10,0,4,0,0,8,3,2] [14] Required := by
  refine priced 58 [(4,p 0x75d31492e520e250622394834518828c2),(2,p 0x7572d492a4a0e21061e314824418820c2),(2,p 0xbaa52924c841c314a1c318818c2)] ?_
  decide +kernel

theorem step38380 : Forces 15 137 15 [1,6,14,12,0,9,10,0,4,0,0,8,3,2] [] Required := by
  refine priced 10002 [(476,p 0x7572d492a4a0e21061e3148),(953,p 0x3ab94a49325071e3148),(476,p 0xbaa52924c841c314a),(1905,p 0x2ea94a488420294a)] ?_
  decide +kernel

theorem step40317 : Forces 15 137 16 [1,6,0,12,14,9,10,0,4,0,0,8,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1d74c524b948389418420a34518828c2),(2,p 0xeae5a9254941c420c24418820c2),(2,p 0x5d5294926420e1c318818c2)] ?_
  decide +kernel

theorem step40318 : Forces 15 137 16 [1,6,15,12,14,9,10,0,4,0,0,8,3,2] [] Required := by
  refine collision 1 4 4 7 33 ?_
  decide +kernel

theorem step40319 : Forces 15 137 16 [1,6,0,12,14,9,10,15,4,0,0,8,3,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step40320 : Forces 15 137 16 [1,6,0,12,14,9,10,0,4,15,0,8,3,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step40321 : Forces 15 137 16 [1,6,0,12,14,9,10,0,4,0,15,8,3,2] [] Required := by
  refine collision 3 5 10 13 26 ?_
  decide +kernel

theorem step38381 : Forces 15 137 15 [1,6,0,12,14,9,10,0,4,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step40317 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40318⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step40319⟩, True.intro⟩, step40320⟩, step40321⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38382 : Forces 15 137 15 [1,6,0,12,0,9,10,14,4,0,0,8,3,2] [] Required := by
  refine priced 10003 [(323,p 0x3ae9ca48b520528e294626414834618830c2),(967,p 0xeae5a9229481e314824418820c2),(323,p 0xa94a48529418c6)] ?_
  decide +kernel

theorem step38383 : Forces 15 137 15 [1,6,0,12,0,9,10,0,4,14,0,8,3,2] [] Required := by
  refine priced 9999 [(448,p 0x3a72d439692e520e290626394834518828c2),(298,p 0x3a72d439692a520e250622394834518828c2),(597,p 0x16b589420294a1c318818c2),(747,p 0x10840529418c6)] ?_
  decide +kernel

theorem step38384 : Forces 15 137 15 [1,6,0,12,0,9,10,0,4,0,14,8,3,2] [] Required := by
  refine priced 10003 [(124,p 0x1d39492e520e25061e394834518828c2),(62,p 0x1d39492e520e25061e39482c418820c2),(125,p 0x1d39492a4a0e25061e39482c418820c2),(1242,p 0x172d492a4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step35129 : Forces 15 137 14 [1,6,0,12,0,9,10,0,4,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step38379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38380⟩, True.intro⟩, step38381⟩, True.intro⟩, True.intro⟩, step38382⟩, True.intro⟩, step38383⟩, step38384⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28437 : Forces 15 137 13 [1,6,0,12,0,9,10,0,4,0,0,8,3,2] [] Required := by
  refine advance 11 14 ?_ step35129
  decide +kernel

theorem step28438 : Forces 15 137 13 [1,6,0,0,12,9,10,0,4,0,0,8,3,2] [] Required := by
  refine priced 9997 [(526,p 0x75d39492e520e250610828f34518828c2),(1579,p 0x1954a524990838b1c318818c2),(1053,p 0x2108)] ?_
  decide +kernel

theorem step28439 : Forces 15 137 13 [1,6,0,0,0,9,10,12,4,0,0,8,3,2] [] Required := by
  refine priced 1000001 [(11905,p 0x75d394916a40a51c528c4cf34618830c2),(23809,p 0x75d394916a40a51c528c4cf34518828c2),(11905,p 0x3ae9ca48b520528e4cf34518828c2),(47619,p 0x1d5cb52452903cd2c418820c2),(11905,p 0x1d5cb52452903cb2c418820c2),(11905,p 0xbaa529234b24318818c2),(11904,p 0xbaa52923491c318818c2)] ?_
  decide +kernel

theorem step28440 : Forces 15 137 13 [1,6,0,0,0,9,10,0,4,12,0,8,3,2] [] Required := by
  refine priced 10003 [(488,p 0x74e5a872d25ca41c520c4cf2c518828c2),(244,p 0x74e5a872d254a41c4a0c3cd2c418820c2),(731,p 0x2d6b26420e3491c318818c2),(1708,p 0x59218c6)] ?_
  decide +kernel

theorem step28441 : Forces 15 137 13 [1,6,0,0,0,9,10,0,4,0,12,8,3,2] [] Required := by
  refine priced 1000001 [(11905,p 0x3a72925ca41c520c4cf34618830c2),(23809,p 0x3a72925ca41c520c4cf34518828c2),(11905,p 0x3a72925ca41c4a0c4cf34518828c2),(47619,p 0x2e5a9254941c420c3cd2c418820c2),(11905,p 0x2e5a9254941c420c3cb2c418820c2),(11905,p 0x152949264a0e34b24318818c2),(11904,p 0x15294926420e3491c318818c2)] ?_
  decide +kernel

theorem step16775 : Forces 15 137 12 [1,6,0,0,0,9,10,0,4,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step28435 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28436⟩, step28437⟩, step28438⟩, True.intro⟩, True.intro⟩, step28439⟩, True.intro⟩, step28440⟩, step28441⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7662 : Forces 15 137 11 [1,6,0,0,0,9,10,0,4,0,0,8,3,2] [] Required := by
  refine advance 11 13 ?_ step16775
  decide +kernel

theorem step7663 : Forces 15 137 11 [1,6,0,0,0,9,0,10,4,0,0,8,3,2] [] Required := by
  refine priced 1 [(1,p 0xb94a50739c59218c6)] ?_
  decide +kernel

theorem step7664 : Forces 15 137 11 [1,6,0,0,0,9,0,0,4,10,0,8,3,2] [] Required := by
  refine priced 10000 [(179,p 0xe9cb50e5a4baa51cc4d134618830c2),(535,p 0xe9cb50e5a4baa51cc44f34518828c2),(715,p 0xb5ac99e39cc3491c318818c2),(357,p 0x111ce71218c6)] ?_
  decide +kernel

theorem step7665 : Forces 15 137 11 [1,6,0,0,0,9,0,0,4,0,10,8,3,2] [] Required := by
  refine priced 1000001 [(11905,p 0x74e524baa51cc4cf34618830c2),(23809,p 0x74e524baa51cc4cf34518828c2),(11905,p 0x74e524baa49cc4cf34518828c2),(47619,p 0x5cb524aa641cc3cd2c418820c2),(11905,p 0x5cb524aa641cc3cb2c418820c2),(11905,p 0x54a5249a639cc34b24318818c2),(11904,p 0x54a5249a239cc3491c318818c2)] ?_
  decide +kernel

theorem step3118 : Forces 15 137 10 [1,6,0,0,0,9,0,0,4,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step7658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7659⟩, step7660⟩, step7661⟩, True.intro⟩, step7662⟩, step7663⟩, True.intro⟩, step7664⟩, step7665⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure15L137
