import Pure16L158C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure16L158
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7799 : Forces 16 158 12 [1,3,0,0,0,0,6,0,9,0,10,0,8,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3e7b167cc524b9683954cf34618830c2),(4,p 0x3e7b166cc524b94839344f34518828c2),(4,p 0x3e63165cb524a9283913cb24418820c2),(2,p 0x6318294a10840d2c91c318818c2)] ?_
  decide +kernel

theorem step7800 : Forces 16 158 12 [1,3,11,0,0,0,6,0,9,0,10,0,8,5,2] [] Required := by
  refine collision 0 3 12 15 15 ?_
  decide +kernel

theorem step13454 : Forces 16 158 13 [1,3,0,11,0,0,6,0,9,0,10,0,8,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41caa6394834618830c2),(4,p 0x1f3d8b3662925ca41c9a2394834518828c2),(4,p 0x1f318b2e5a9254941c89e294824418820c2),(2,p 0xc630529421081a294a1c318818c2)] ?_
  decide +kernel

theorem step13455 : Forces 16 158 13 [1,3,12,11,0,0,6,0,9,0,10,0,8,5,2] [] Required := by
  refine collision 1 3 12 15 15 ?_
  decide +kernel

theorem step13456 : Forces 16 158 13 [1,3,0,11,12,0,6,0,9,0,10,0,8,5,2] [] Required := by
  refine priced 10004 [(192,p 0xf9ec59f35492e5a0e54931441883c718838c2),(193,p 0xf9ec59b31492e5a0e4c8314398834518828c2),(577,p 0xf9ec5992d492e520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step20350 : Forces 16 158 15 [1,3,0,11,0,12,6,0,9,0,10,0,8,5,2] [14] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290626394834618830c2),(4,p 0xf9ec59b31492e520e250622394834518828c2),(4,p 0xf98c5972d492a4a0e21061e294824418820c2),(2,p 0x318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step20351 : Forces 16 158 15 [1,3,14,11,0,12,6,0,9,0,10,0,8,5,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step20352 : Forces 16 158 15 [1,3,0,11,14,12,6,0,9,0,10,0,8,5,2] [] Required := by
  refine priced 10006 [(253,p 0x7cf62cf9ea4972d0716830941442083c718838c2),(50,p 0x3e7b166cc524b96838a4184a0a34618830c2),(202,p 0x3e7b166cc524b948389418420a34618830c2),(354,p 0x3e7b1664b524b948389418420a2c518828c2)] ?_
  decide +kernel

theorem step20353 : Forces 16 158 15 [1,3,0,11,0,12,6,14,9,0,10,0,8,5,2] [] Required := by
  refine priced 9999 [(833,p 0x3e7b1664b5245a9029472239482c518828c2),(278,p 0x3e7b1664b5245a9029471e314824418820c2),(278,p 0xb528294a1c318818c2),(555,p 0x5294)] ?_
  decide +kernel

theorem step24269 : Forces 16 158 17 [1,3,0,11,0,12,6,0,9,14,10,0,8,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf62c7b1431892e5a0e290626394834618830c2),(4,p 0x7cf62c6b1431892e520e250622394834518828c2),(4,p 0x1f318b2a4a0e21061e294824418820c2),(2,p 0x18c608420294a1c318818c2)] ?_
  decide +kernel

theorem step24270 : Forces 16 158 17 [1,3,16,11,0,12,6,0,9,14,10,0,8,5,2] [] Required := by
  refine priced 5 [(1,p 0x1f318b264a0e21061e3148)] ?_
  decide +kernel

theorem step25624 : Forces 16 158 18 [1,3,0,11,16,12,6,0,9,14,10,0,8,5,2] [17] Required := by
  refine priced 118 [(4,p 0x1f3d8b1ec50c624b96838a4184a0a34618830c2),(4,p 0x1f3d8b1ac50c624b948389418420a34518828c2),(4,p 0x3e631654941c420c24418820c2),(2,p 0xc63042101c318818c2)] ?_
  decide +kernel

theorem step25625 : Forces 16 158 18 [1,3,17,11,16,12,6,0,9,14,10,0,8,5,2] [] Required := by
  refine collision 2 4 4 6 28 ?_
  decide +kernel

theorem step25626 : Forces 16 158 18 [1,3,0,11,16,12,6,17,9,14,10,0,8,5,2] [] Required := by
  refine collision 6 8 8 10 23 ?_
  decide +kernel

theorem step25627 : Forces 16 158 18 [1,3,0,11,16,12,6,0,9,14,10,17,8,5,2] [] Required := by
  refine collision 3 5 10 12 27 ?_
  decide +kernel

theorem step24271 : Forces 16 158 17 [1,3,0,11,16,12,6,0,9,14,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step25624 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25625⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25626⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25627⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24272 : Forces 16 158 17 [1,3,0,11,0,12,6,16,9,14,10,0,8,5,2] [] Required := by
  refine priced 10000 [(667,p 0x3e7b16318a2239482c518828c2),(666,p 0x1f358b1e314824418820c2)] ?_
  decide +kernel

theorem step24273 : Forces 16 158 17 [1,3,0,11,0,12,6,0,9,14,10,16,8,5,2] [] Required := by
  refine collision 9 11 11 13 24 ?_
  decide +kernel

theorem step22466 : Forces 16 158 16 [1,3,0,11,0,12,6,0,9,14,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step24269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24270⟩, True.intro⟩, step24271⟩, True.intro⟩, True.intro⟩, step24272⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24273⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20354 : Forces 16 158 15 [1,3,0,11,0,12,6,0,9,14,10,0,8,5,2] [] Required := by
  refine advance 12 15 ?_ step22466
  decide +kernel

theorem step20355 : Forces 16 158 15 [1,3,0,11,0,12,6,0,9,0,10,14,8,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f31492e5a0e290626394834618830c2),(4,p 0x1b31492e520e250622394834518828c2),(4,p 0x172d492a4a0e21061e294824418820c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step18123 : Forces 16 158 14 [1,3,0,11,0,12,6,0,9,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step20350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20351⟩, True.intro⟩, step20352⟩, True.intro⟩, True.intro⟩, step20353⟩, True.intro⟩, step20354⟩, True.intro⟩, step20355⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13457 : Forces 16 158 13 [1,3,0,11,0,12,6,0,9,0,10,0,8,5,2] [] Required := by
  refine advance 12 14 ?_ step18123
  decide +kernel

theorem step13458 : Forces 16 158 13 [1,3,0,11,0,0,6,12,9,0,10,0,8,5,2] [] Required := by
  refine priced 9999 [(833,p 0xf9ec5992d4916a40b51c9a239482c518828c2),(417,p 0x7cc62cb96a48a52089e294824418820c2)] ?_
  decide +kernel

theorem step20356 : Forces 16 158 15 [1,3,0,11,0,0,6,0,9,12,10,0,8,5,2] [14] Required := by
  refine priced 118 [(4,p 0xf9ec58f62863125cb41caa6394834618830c2),(4,p 0xf9ec58d62863125ca41c9a2394834518828c2),(4,p 0x3e631654941c89e294824418820c2),(2,p 0x631821081a294a1c318818c2)] ?_
  decide +kernel

theorem step20357 : Forces 16 158 15 [1,3,14,11,0,0,6,0,9,12,10,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x631821081a294a)] ?_
  decide +kernel

theorem step20358 : Forces 16 158 15 [1,3,0,11,14,0,6,0,9,12,10,0,8,5,2] [] Required := by
  refine priced 51 [(1,p 0x7cf62c7b1435892e5a0e54931441883c718838c2),(1,p 0x3e7b16358a2e520e4c831439882c518828c2),(3,p 0x3e7b16318a2e520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step24274 : Forces 16 158 17 [1,3,0,11,0,14,6,0,9,12,10,0,8,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf62c7b1431892e5a0e290626394834618830c2),(4,p 0x7cf62c6b1431892e520e250622394834518828c2),(4,p 0x1f318b2a4a0e21061e294824418820c2),(2,p 0x18c608420294a1c318818c2)] ?_
  decide +kernel

theorem step24275 : Forces 16 158 17 [1,3,16,11,0,14,6,0,9,12,10,0,8,5,2] [] Required := by
  refine collision 0 4 8 11 31 ?_
  decide +kernel

theorem step25628 : Forces 16 158 18 [1,3,0,11,16,14,6,0,9,12,10,0,8,5,2] [17] Required := by
  refine priced 118 [(4,p 0x1f3d8b1ec50c624b96838a4184a0a34618830c2),(4,p 0x1f3d8b1ac50c624b948389418420a34518828c2),(4,p 0x3e631654941c420c24418820c2),(2,p 0xc63042101c318818c2)] ?_
  decide +kernel

theorem step25629 : Forces 16 158 18 [1,3,17,11,16,14,6,0,9,12,10,0,8,5,2] [] Required := by
  refine collision 1 4 8 11 31 ?_
  decide +kernel

theorem step26084 : Forces 16 158 19 [1,3,0,11,16,14,6,17,9,12,10,0,8,5,2] [18] Required := by
  refine priced 118 [(4,p 0xf9ec58f628631234618830c2),(4,p 0xf9ec58d628631234518828c2),(4,p 0x3e631624418820c2),(2,p 0x63181c318818c2)] ?_
  decide +kernel

theorem step26085 : Forces 16 158 19 [1,3,18,11,16,14,6,17,9,12,10,0,8,5,2] [] Required := by
  refine collision 0 3 9 11 22 ?_
  decide +kernel

theorem step26086 : Forces 16 158 19 [1,3,0,11,16,14,6,17,9,12,10,18,8,5,2] [] Required := by
  refine collision 8 11 11 14 31 ?_
  decide +kernel

theorem step25630 : Forces 16 158 18 [1,3,0,11,16,14,6,17,9,12,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step26084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26085⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step26086⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step25631 : Forces 16 158 18 [1,3,0,11,16,14,6,0,9,12,10,17,8,5,2] [] Required := by
  refine collision 4 6 11 14 30 ?_
  decide +kernel

theorem step24276 : Forces 16 158 17 [1,3,0,11,16,14,6,0,9,12,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step25628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step25629⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25630⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25631⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24277 : Forces 16 158 17 [1,3,0,11,0,14,6,16,9,12,10,0,8,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step24278 : Forces 16 158 17 [1,3,0,11,0,14,6,0,9,12,10,16,8,5,2] [] Required := by
  refine collision 8 11 11 15 31 ?_
  decide +kernel

theorem step22467 : Forces 16 158 16 [1,3,0,11,0,14,6,0,9,12,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step24274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24275⟩, True.intro⟩, step24276⟩, True.intro⟩, True.intro⟩, step24277⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24278⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20359 : Forces 16 158 15 [1,3,0,11,0,14,6,0,9,12,10,0,8,5,2] [] Required := by
  refine advance 12 15 ?_ step22467
  decide +kernel

theorem step20360 : Forces 16 158 15 [1,3,0,11,0,0,6,14,9,12,10,0,8,5,2] [] Required := by
  refine priced 25 [(1,p 0x1f3d8b1ac50c6249a2394834518828c2),(1,p 0xf9ec58c6289a239482c518828c2),(1,p 0x7cc62c89e294824418820c2)] ?_
  decide +kernel

theorem step20361 : Forces 16 158 15 [1,3,0,11,0,0,6,0,9,12,10,14,8,5,2] [] Required := by
  refine collision 9 11 11 13 22 ?_
  decide +kernel

theorem step18124 : Forces 16 158 14 [1,3,0,11,0,0,6,0,9,12,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step20356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20357⟩, True.intro⟩, step20358⟩, step20359⟩, True.intro⟩, step20360⟩, True.intro⟩, True.intro⟩, True.intro⟩, step20361⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13459 : Forces 16 158 13 [1,3,0,11,0,0,6,0,9,12,10,0,8,5,2] [] Required := by
  refine advance 12 14 ?_ step18124
  decide +kernel

theorem step13460 : Forces 16 158 13 [1,3,0,11,0,0,6,0,9,0,10,12,8,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925cb41caa6394834618830c2),(4,p 0x3662925ca41c9a2394834518828c2),(4,p 0x2e5a9254941c89e294824418820c2),(2,p 0x529421081a294a1c318818c2)] ?_
  decide +kernel

theorem step7801 : Forces 16 158 12 [1,3,0,11,0,0,6,0,9,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step13454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13455⟩, True.intro⟩, step13456⟩, step13457⟩, True.intro⟩, step13458⟩, True.intro⟩, step13459⟩, True.intro⟩, step13460⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13461 : Forces 16 158 13 [1,3,0,0,11,0,6,0,9,0,10,0,8,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41ca92628f34618830c2),(4,p 0x1f3d8b3662925ca41c990628f34518828c2),(4,p 0x1f318b2e5a9254941c88e628b24418820c2),(2,p 0xc630529421080c63091c318818c2)] ?_
  decide +kernel

theorem step13462 : Forces 16 158 13 [1,3,12,0,11,0,6,0,9,0,10,0,8,5,2] [] Required := by
  refine collision 1 3 12 15 15 ?_
  decide +kernel

theorem step13463 : Forces 16 158 13 [1,3,0,12,11,0,6,0,9,0,10,0,8,5,2] [] Required := by
  refine priced 10004 [(192,p 0xf9ec59f35492e5a0e54931441883c718838c2),(193,p 0xf9ec59b31492e5a0e4c8314398834518828c2),(577,p 0xf9ec5992d492e520e4c731439882c518828c2)] ?_
  decide +kernel

theorem step20362 : Forces 16 158 15 [1,3,0,0,11,12,6,0,9,0,10,0,8,5,2] [14] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290612828f34618830c2),(4,p 0xf9ec59b31492e520e250610828f34518828c2),(4,p 0x7cc62cb96a495250710830b24418820c2),(2,p 0x6318294a1084091c318818c2)] ?_
  decide +kernel

theorem step20363 : Forces 16 158 15 [1,3,14,0,11,12,6,0,9,0,10,0,8,5,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step20364 : Forces 16 158 15 [1,3,0,14,11,12,6,0,9,0,10,0,8,5,2] [] Required := by
  refine priced 10006 [(253,p 0x7cf62cf9ea4972d0716830941442083c718838c2),(50,p 0x3e7b166cc524b96838a4184a0a34618830c2),(202,p 0x3e7b166cc524b948389418420a34618830c2),(354,p 0x3e7b1664b524b948389418420a2c518828c2)] ?_
  decide +kernel

theorem step20365 : Forces 16 158 15 [1,3,0,0,11,12,6,14,9,0,10,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step20366 : Forces 16 158 15 [1,3,0,0,11,12,6,0,9,14,10,0,8,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step20367 : Forces 16 158 15 [1,3,0,0,11,12,6,0,9,0,10,14,8,5,2] [] Required := by
  refine collision 4 7 11 15 29 ?_
  decide +kernel

theorem step18125 : Forces 16 158 14 [1,3,0,0,11,12,6,0,9,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step20362 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20363⟩, step20364⟩, True.intro⟩, True.intro⟩, True.intro⟩, step20365⟩, True.intro⟩, step20366⟩, True.intro⟩, step20367⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13464 : Forces 16 158 13 [1,3,0,0,11,12,6,0,9,0,10,0,8,5,2] [] Required := by
  refine advance 12 14 ?_ step18125
  decide +kernel

theorem step13465 : Forces 16 158 13 [1,3,0,0,11,0,6,12,9,0,10,0,8,5,2] [] Required := by
  refine priced 9999 [(144,p 0xf9ec59b314916a40b51ca9262913c618830c2),(144,p 0xf9ec59b314916a40b51c992628f34518828c2),(431,p 0xf9ec59b314916a40b51c992628f2c518828c2),(144,p 0xf9ec59b314916a40a51c990628f2c518828c2),(504,p 0x6318294a0c63091c318818c2)] ?_
  decide +kernel

theorem step20368 : Forces 16 158 15 [1,3,0,0,11,0,6,0,9,12,10,0,8,5,2] [14] Required := by
  refine priced 118 [(4,p 0xf9ec58f62863125cb41ca92628f34618830c2),(4,p 0xf9ec58d62863125ca41c990628f34518828c2),(4,p 0x3e631654941c88e628b24418820c2),(2,p 0x631821080c63091c318818c2)] ?_
  decide +kernel

theorem step20369 : Forces 16 158 15 [1,3,14,0,11,0,6,0,9,12,10,0,8,5,2] [] Required := by
  refine priced 9998 [(833,p 0x7cf62c6b1431892e520e4c831478a41852082902),(834,p 0x318c1084073182108),(833,p 0x1084063182108)] ?_
  decide +kernel

theorem step24279 : Forces 16 158 17 [1,3,0,14,11,0,6,0,9,12,10,0,8,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf62c7b1431892e5a0e549314398834618830c2),(4,p 0x7cf62c6b1431892e520e4c8314398834518828c2),(4,p 0xf98c595250722398a24418820c2),(2,p 0x18c608420318c1c318818c2)] ?_
  decide +kernel

theorem step25632 : Forces 16 158 18 [1,3,16,14,11,0,6,0,9,12,10,0,8,5,2] [17] Required := by
  refine priced 118 [(4,p 0x3e7b163d8a18c4972d072a498a1cc40c61863083182),(4,p 0xf9ec58d62863125ca41c99062873103186),(4,p 0xf98c595250722398a),(2,p 0x18c608420318c)] ?_
  decide +kernel

theorem step25633 : Forces 16 158 18 [1,3,16,14,11,17,6,0,9,12,10,0,8,5,2] [] Required := by
  refine collision 0 4 4 7 34 ?_
  decide +kernel

theorem step25634 : Forces 16 158 18 [1,3,16,14,11,0,6,17,9,12,10,0,8,5,2] [] Required := by
  refine collision 1 5 6 10 44 ?_
  decide +kernel

theorem step25635 : Forces 16 158 18 [1,3,16,14,11,0,6,0,9,12,10,17,8,5,2] [] Required := by
  refine collision 2 4 11 14 30 ?_
  decide +kernel

theorem step24280 : Forces 16 158 17 [1,3,16,14,11,0,6,0,9,12,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step25632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25633⟩, True.intro⟩, step25634⟩, True.intro⟩, True.intro⟩, True.intro⟩, step25635⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step24281 : Forces 16 158 17 [1,3,0,14,11,16,6,0,9,12,10,0,8,5,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step24282 : Forces 16 158 17 [1,3,0,14,11,0,6,16,9,12,10,0,8,5,2] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step24283 : Forces 16 158 17 [1,3,0,14,11,0,6,0,9,12,10,16,8,5,2] [] Required := by
  refine collision 8 11 11 15 31 ?_
  decide +kernel

theorem step22468 : Forces 16 158 16 [1,3,0,14,11,0,6,0,9,12,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step24279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24280⟩, True.intro⟩, True.intro⟩, step24281⟩, True.intro⟩, step24282⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24283⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20370 : Forces 16 158 15 [1,3,0,14,11,0,6,0,9,12,10,0,8,5,2] [] Required := by
  refine advance 12 15 ?_ step22468
  decide +kernel

theorem step20371 : Forces 16 158 15 [1,3,0,0,11,14,6,0,9,12,10,0,8,5,2] [] Required := by
  refine collision 4 7 8 11 31 ?_
  decide +kernel

theorem step20372 : Forces 16 158 15 [1,3,0,0,11,0,6,14,9,12,10,0,8,5,2] [] Required := by
  refine priced 9998 [(769,p 0x1f3d8b1ac50c624990628f2c518828c2),(769,p 0xd63078c628b1c318818c2),(770,p 0x18c61218c6)] ?_
  decide +kernel

theorem step20373 : Forces 16 158 15 [1,3,0,0,11,0,6,0,9,12,10,14,8,5,2] [] Required := by
  refine collision 9 11 11 13 22 ?_
  decide +kernel

theorem step18126 : Forces 16 158 14 [1,3,0,0,11,0,6,0,9,12,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step20368 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20369⟩, step20370⟩, True.intro⟩, step20371⟩, True.intro⟩, step20372⟩, True.intro⟩, True.intro⟩, True.intro⟩, step20373⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13466 : Forces 16 158 13 [1,3,0,0,11,0,6,0,9,12,10,0,8,5,2] [] Required := by
  refine advance 12 14 ?_ step18126
  decide +kernel

theorem step13467 : Forces 16 158 13 [1,3,0,0,11,0,6,0,9,0,10,12,8,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925cb41ca92628f34618830c2),(4,p 0x3662925ca41c990628f34518828c2),(4,p 0x2e5a9254941c88e628b24418820c2),(2,p 0x529421080c63091c318818c2)] ?_
  decide +kernel

theorem step7802 : Forces 16 158 12 [1,3,0,0,11,0,6,0,9,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step13461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13462⟩, step13463⟩, True.intro⟩, step13464⟩, True.intro⟩, step13465⟩, True.intro⟩, step13466⟩, True.intro⟩, step13467⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13468 : Forces 16 158 13 [1,3,0,0,0,11,6,0,9,0,10,0,8,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b3e62925cb41c520c4cf34618830c2),(4,p 0x1f3d8b3662925ca41c4a0c44f34518828c2),(4,p 0x1f318b2e5a9254941c420c3cb24418820c2),(2,p 0x18c60a52842102c91c318818c2)] ?_
  decide +kernel

theorem step13469 : Forces 16 158 13 [1,3,12,0,0,11,6,0,9,0,10,0,8,5,2] [] Required := by
  refine collision 1 3 12 15 15 ?_
  decide +kernel

theorem step20374 : Forces 16 158 15 [1,3,0,12,0,11,6,0,9,0,10,0,8,5,2] [14] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290626394834618830c2),(4,p 0xf9ec59b31492e520e250622394834518828c2),(4,p 0xf98c5972d492a4a0e21061e294824418820c2),(2,p 0x318c14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step20375 : Forces 16 158 15 [1,3,14,12,0,11,6,0,9,0,10,0,8,5,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step20376 : Forces 16 158 15 [1,3,0,12,14,11,6,0,9,0,10,0,8,5,2] [] Required := by
  refine priced 10006 [(253,p 0x7cf62cf9ea4972d0716830941442083c718838c2),(50,p 0x3e7b166cc524b96838a4184a0a34618830c2),(202,p 0x3e7b166cc524b948389418420a34618830c2),(354,p 0x3e7b1664b524b948389418420a2c518828c2)] ?_
  decide +kernel

theorem step20377 : Forces 16 158 15 [1,3,0,12,0,11,6,14,9,0,10,0,8,5,2] [] Required := by
  refine priced 9999 [(833,p 0x3e7b1664b5245a9029472239482c518828c2),(278,p 0x3e7b1664b5245a9029471e314824418820c2),(278,p 0xb528294a1c318818c2),(555,p 0x5294)] ?_
  decide +kernel

theorem step24284 : Forces 16 158 17 [1,3,0,12,0,11,6,0,9,14,10,0,8,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf62c7b1431892e5a0e290626394834618830c2),(4,p 0x7cf62c6b1431892e520e250622394834518828c2),(4,p 0x1f318b2a4a0e21061e294824418820c2),(2,p 0x18c608420294a1c318818c2)] ?_
  decide +kernel

theorem step24285 : Forces 16 158 17 [1,3,16,12,0,11,6,0,9,14,10,0,8,5,2] [] Required := by
  refine priced 5 [(1,p 0x1f318b264a0e21061e3148)] ?_
  decide +kernel

theorem step24286 : Forces 16 158 17 [1,3,0,12,16,11,6,0,9,14,10,0,8,5,2] [] Required := by
  refine collision 4 7 8 11 33 ?_
  decide +kernel

theorem step24287 : Forces 16 158 17 [1,3,0,12,0,11,6,16,9,14,10,0,8,5,2] [] Required := by
  refine collision 5 8 8 11 33 ?_
  decide +kernel

theorem step24288 : Forces 16 158 17 [1,3,0,12,0,11,6,0,9,14,10,16,8,5,2] [] Required := by
  refine collision 9 11 11 13 24 ?_
  decide +kernel

theorem step22469 : Forces 16 158 16 [1,3,0,12,0,11,6,0,9,14,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step24284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24285⟩, True.intro⟩, step24286⟩, True.intro⟩, True.intro⟩, step24287⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24288⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20378 : Forces 16 158 15 [1,3,0,12,0,11,6,0,9,14,10,0,8,5,2] [] Required := by
  refine advance 12 15 ?_ step22469
  decide +kernel

theorem step20379 : Forces 16 158 15 [1,3,0,12,0,11,6,0,9,0,10,14,8,5,2] [] Required := by
  refine priced 118 [(4,p 0x1f31492e5a0e290626394834618830c2),(4,p 0x1b31492e520e250622394834518828c2),(4,p 0x172d492a4a0e21061e294824418820c2),(2,p 0x14a508420294a1c318818c2)] ?_
  decide +kernel

theorem step18127 : Forces 16 158 14 [1,3,0,12,0,11,6,0,9,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step20374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20375⟩, True.intro⟩, step20376⟩, True.intro⟩, True.intro⟩, step20377⟩, True.intro⟩, step20378⟩, True.intro⟩, step20379⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13470 : Forces 16 158 13 [1,3,0,12,0,11,6,0,9,0,10,0,8,5,2] [] Required := by
  refine advance 12 14 ?_ step18127
  decide +kernel

theorem step20380 : Forces 16 158 15 [1,3,0,0,12,11,6,0,9,0,10,0,8,5,2] [14] Required := by
  refine priced 118 [(4,p 0xf9ec59f31492e5a0e290612828f34618830c2),(4,p 0xf9ec59b31492e520e250610828f34518828c2),(4,p 0x7cc62cb96a495250710830b24418820c2),(2,p 0x6318294a1084091c318818c2)] ?_
  decide +kernel

theorem step20381 : Forces 16 158 15 [1,3,14,0,12,11,6,0,9,0,10,0,8,5,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step20382 : Forces 16 158 15 [1,3,0,14,12,11,6,0,9,0,10,0,8,5,2] [] Required := by
  refine priced 10006 [(253,p 0x7cf62cf9ea4972d0716830941442083c718838c2),(50,p 0x3e7b166cc524b96838a4184a0a34618830c2),(202,p 0x3e7b166cc524b948389418420a34618830c2),(354,p 0x3e7b1664b524b948389418420a2c518828c2)] ?_
  decide +kernel

theorem step20383 : Forces 16 158 15 [1,3,0,0,12,11,6,14,9,0,10,0,8,5,2] [] Required := by
  refine collision 4 6 7 9 23 ?_
  decide +kernel

theorem step20384 : Forces 16 158 15 [1,3,0,0,12,11,6,0,9,14,10,0,8,5,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step20385 : Forces 16 158 15 [1,3,0,0,12,11,6,0,9,0,10,14,8,5,2] [] Required := by
  refine collision 4 7 11 15 29 ?_
  decide +kernel

theorem step18128 : Forces 16 158 14 [1,3,0,0,12,11,6,0,9,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step20380 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20381⟩, step20382⟩, True.intro⟩, True.intro⟩, True.intro⟩, step20383⟩, True.intro⟩, step20384⟩, True.intro⟩, step20385⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13471 : Forces 16 158 13 [1,3,0,0,12,11,6,0,9,0,10,0,8,5,2] [] Required := by
  refine advance 12 14 ?_ step18128
  decide +kernel

theorem step13472 : Forces 16 158 13 [1,3,0,0,0,11,6,12,9,0,10,0,8,5,2] [] Required := by
  refine priced 10000 [(49,p 0xf9ec59f354916a40b51c528c4cf2c518828c2),(50,p 0x7cf62cd98a48b5205a8e4cf2c518828c2),(518,p 0x7cf62cc96a48b5205a8e4cf2c518828c2),(50,p 0x7cf62cc96a48b5205a8e4cf24418820c2),(49,p 0x7cf62cc96a48b520528e44b24418820c2),(642,p 0x3e63165cb52452903cb24418820c2)] ?_
  decide +kernel

theorem step13473 : Forces 16 158 13 [1,3,0,0,0,11,6,0,9,12,10,0,8,5,2] [] Required := by
  refine priced 99 [(4,p 0xf9ec58f6287b1264b41c5a0c4d13c718838c2),(2,p 0xf9ec58e62863125cb41c520c44f2c518828c2),(2,p 0x318c26420e2c91c318818c2),(5,p 0xc63042102c91c318818c2),(4,p 0x2108)] ?_
  decide +kernel

theorem step13474 : Forces 16 158 13 [1,3,0,0,0,11,6,0,9,0,10,12,8,5,2] [] Required := by
  refine priced 118 [(4,p 0x3e62925cb41c520c4cf34618830c2),(4,p 0x3662925ca41c4a0c44f34518828c2),(4,p 0x2e5a9254941c420c3cb24418820c2),(2,p 0xa52842102c91c318818c2)] ?_
  decide +kernel

theorem step7803 : Forces 16 158 12 [1,3,0,0,0,11,6,0,9,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step13468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13469⟩, step13470⟩, step13471⟩, True.intro⟩, True.intro⟩, step13472⟩, True.intro⟩, step13473⟩, True.intro⟩, step13474⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7804 : Forces 16 158 12 [1,3,0,0,0,0,6,11,9,0,10,0,8,5,2] [] Required := by
  refine priced 9999 [(278,p 0x1f3d8b3662922d4816a3954cf2c518828c2),(555,p 0x1f3d8b325a922d4816a39344f2c518828c2),(278,p 0xf98c5972d4914a4113cb24418820c2),(278,p 0x318c14a50d2c91c318818c2)] ?_
  decide +kernel

theorem step7805 : Forces 16 158 12 [1,3,0,0,0,0,6,0,9,11,10,0,8,5,2] [] Required := by
  refine priced 9999 [(833,p 0x1f3d8b1ac50c624b96839344f2c518828c2),(834,p 0x318c10840f2c91c318818c2),(833,p 0x6962108)] ?_
  decide +kernel

theorem step7806 : Forces 16 158 12 [1,3,0,0,0,0,6,0,9,0,10,11,8,5,2] [] Required := by
  refine priced 118 [(4,p 0x7cc524b9683954cf34618830c2),(4,p 0x6cc524b94839344f34518828c2),(4,p 0x5cb524a9283913cb24418820c2),(2,p 0x294a10840d2c91c318818c2)] ?_
  decide +kernel

theorem step3505 : Forces 16 158 11 [1,3,0,0,0,0,6,0,9,0,10,0,8,5,2] [] Required := by
  refine splitGap ?_ step7799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7800⟩, step7801⟩, step7802⟩, step7803⟩, True.intro⟩, step7804⟩, True.intro⟩, step7805⟩, True.intro⟩, step7806⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3506 : Forces 16 158 11 [1,3,0,0,0,0,6,0,9,0,0,10,8,5,2] [] Required := by
  refine priced 9999 [(212,p 0x1f7cd524a94839344f34518828c2),(42,p 0x1f6cc524a94839344f34518828c2),(85,p 0x1f6cc524a9483933cf34518828c2),(212,p 0x1f6cc524a9483933cf2c518828c2),(42,p 0x1f64b524a9483933cf24418820c2),(466,p 0x195cb524a9283913cb24418820c2),(551,p 0x195ca524992838f3cb1c318818c2),(127,p 0xa5286962108)] ?_
  decide +kernel

theorem step3507 : Forces 16 158 11 [1,3,0,0,0,0,6,0,0,9,0,0,8,5,2] [10] Required := by
  refine priced 118 [(4,p 0x7df3d6a32b9683954cf34618830c2),(4,p 0x7df356a32b94839344f34518828c2),(4,p 0x7d92d6a2ea9283913cb24418820c2),(2,p 0x64b5ac990840d2c91c318818c2)] ?_
  decide +kernel

theorem step3508 : Forces 16 158 11 [1,3,10,0,0,0,6,0,0,9,0,0,8,5,2] [] Required := by
  refine collision 1 3 12 14 13 ?_
  decide +kernel

theorem step7807 : Forces 16 158 12 [1,3,0,10,0,0,6,0,0,9,0,0,8,5,2] [11] Required := by
  refine priced 118 [(4,p 0x3ef9eb5195cb41caa6394834618830c2),(4,p 0x3ef9ab5195ca41c9a2394834518828c2),(4,p 0x3ec96b51754941c89e294824418820c2),(2,p 0xc96b59321081a294a1c318818c2)] ?_
  decide +kernel

theorem step7808 : Forces 16 158 12 [1,3,11,10,0,0,6,0,0,9,0,0,8,5,2] [] Required := by
  refine collision 0 3 12 15 15 ?_
  decide +kernel

theorem step7809 : Forces 16 158 12 [1,3,0,10,11,0,6,0,0,9,0,0,8,5,2] [] Required := by
  refine priced 10002 [(155,p 0x1f7cf5a8dae5a0e54931441883c718838c2),(620,p 0x1f7cd5a8bae520e4c831439882c518828c2),(233,p 0x1f6cc5a8baa520e44731439882c518828c2),(77,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step13475 : Forces 16 158 13 [1,3,0,10,0,11,6,0,0,9,0,0,8,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f7cf5a8cae5a0e290626394834618830c2),(4,p 0x1f7cd5a8cae520e250622394834518828c2),(4,p 0x1f64b5a8baa4a0e21061e294824418820c2),(2,p 0x325ad64c8420294a1c318818c2)] ?_
  decide +kernel

theorem step13476 : Forces 16 158 13 [1,3,12,10,0,11,6,0,0,9,0,0,8,5,2] [] Required := by
  refine collision 1 3 12 15 15 ?_
  decide +kernel

theorem step13477 : Forces 16 158 13 [1,3,0,10,12,11,6,0,0,9,0,0,8,5,2] [] Required := by
  refine priced 10004 [(267,p 0x7df3d6a32b96838a4184a0a3c618830c2),(400,p 0x7df356a32b948389418420a2c518828c2),(133,p 0x3ec96b51754941c420c2c418820c2),(133,p 0x3ec96b51754941c420c24418820c2),(134,p 0x3ec96b5174c941c420c24418820c2),(133,p 0x195cb5a8aa2420e1c318818c2)] ?_
  decide +kernel

theorem step13478 : Forces 16 158 13 [1,3,0,10,0,11,6,12,0,9,0,0,8,5,2] [] Required := by
  refine priced 10002 [(156,p 0xfbe7ad464b4a05a4e29262641483c718838c2),(391,p 0xfbe7ad464b4a05a4e292622414834518828c2),(156,p 0x7d92d6a2e525025271e314824418820c2),(235,p 0x7d92d6a2e525025271e294824418820c2),(156,p 0x7d92d6a2a525025271e294824418820c2),(156,p 0x32b96b5094a4294a1c318818c2)] ?_
  decide +kernel

theorem step20386 : Forces 16 158 15 [1,3,0,10,0,11,6,0,12,9,0,0,8,5,2] [14] Required := by
  refine priced 118 [(4,p 0xfbe7ad431692e5a0e290626394834618830c2),(4,p 0xfbe6ad431692e520e250622394834518828c2),(4,p 0xfb25ad42d692a4a0e21061e294824418820c2),(2,p 0xc96b588420294a1c318818c2)] ?_
  decide +kernel

theorem step20387 : Forces 16 158 15 [1,3,14,10,0,11,6,0,12,9,0,0,8,5,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step20388 : Forces 16 158 15 [1,3,0,10,14,11,6,0,12,9,0,0,8,5,2] [] Required := by
  refine priced 51 [(2,p 0x7df3d6a1cb4972d0714830941442083c718838c2),(1,p 0x3ef9ab50c5a4b94838a418420a2c518828c2),(2,p 0x1f64b5a85ad254941c420c24418820c2)] ?_
  decide +kernel

theorem step20389 : Forces 16 158 15 [1,3,0,10,0,11,6,14,12,9,0,0,8,5,2] [] Required := by
  refine priced 10002 [(417,p 0xfb662d42d691e394824418820c2),(416,p 0xfb662d42d691e314824418820c2),(417,p 0xfb25ad42d691e314824418820c2),(417,p 0xfb25ad42d691e294824418820c2),(1666,p 0xb5ac294a)] ?_
  decide +kernel

theorem step24289 : Forces 16 158 17 [1,3,0,10,0,11,6,0,12,9,14,0,8,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf62c7b1431892e5a0e290626394834618830c2),(4,p 0x7cf62c6b1431892e520e250622394834518828c2),(4,p 0x1f318b2a4a0e21061e294824418820c2),(2,p 0x18c608420294a1c318818c2)] ?_
  decide +kernel

theorem step24290 : Forces 16 158 17 [1,3,16,10,0,11,6,0,12,9,14,0,8,5,2] [] Required := by
  refine priced 5 [(1,p 0x1f318b264a0e21061e3148)] ?_
  decide +kernel

theorem step24291 : Forces 16 158 17 [1,3,0,10,16,11,6,0,12,9,14,0,8,5,2] [] Required := by
  refine priced 9996 [(111,p 0x3e7b163d8a1ec4992d0716830a4144a083c718838c2),(333,p 0x3e7b163d8a1ec4972d0714830941442083c718838c2),(556,p 0x3e631654941c420c24418820c2)] ?_
  decide +kernel

theorem step24292 : Forces 16 158 17 [1,3,0,10,0,11,6,16,12,9,14,0,8,5,2] [] Required := by
  refine priced 9996 [(333,p 0x7cf62c7b14318926414834618830c2),(667,p 0x1f358b1e314824418820c2),(333,p 0x1f318b1e314824418820c2)] ?_
  decide +kernel

theorem step24293 : Forces 16 158 17 [1,3,0,10,0,11,6,0,12,9,14,16,8,5,2] [] Required := by
  refine priced 118 [(4,p 0x2e5a0e290626394834618830c2),(4,p 0x2e520e250622394834518828c2),(4,p 0x2a4a0e21061e294824418820c2),(2,p 0x8420294a1c318818c2)] ?_
  decide +kernel

theorem step22470 : Forces 16 158 16 [1,3,0,10,0,11,6,0,12,9,14,0,8,5,2] [] Required := by
  refine splitGap ?_ step24289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24290⟩, True.intro⟩, step24291⟩, True.intro⟩, True.intro⟩, step24292⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24293⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20390 : Forces 16 158 15 [1,3,0,10,0,11,6,0,12,9,14,0,8,5,2] [] Required := by
  refine advance 12 15 ?_ step22470
  decide +kernel

theorem step20391 : Forces 16 158 15 [1,3,0,10,0,11,6,0,12,9,0,14,8,5,2] [] Required := by
  refine priced 40 [(1,p 0x3e6ad431692a520e25061e39482c518828c2),(1,p 0x3e6ad431692a520e25061e39482c418820c2),(4,p 0x365ad42d692a4a0e21061e314824418820c2),(4,p 0x294a)] ?_
  decide +kernel

theorem step18129 : Forces 16 158 14 [1,3,0,10,0,11,6,0,12,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step20386 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20387⟩, True.intro⟩, step20388⟩, True.intro⟩, True.intro⟩, step20389⟩, True.intro⟩, True.intro⟩, step20390⟩, step20391⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13479 : Forces 16 158 13 [1,3,0,10,0,11,6,0,12,9,0,0,8,5,2] [] Required := by
  refine advance 12 14 ?_ step18129
  decide +kernel

theorem step13480 : Forces 16 158 13 [1,3,0,10,0,11,6,0,0,9,12,0,8,5,2] [] Required := by
  refine priced 10002 [(131,p 0xf9ec58f628dae5a0e29062241483c618830c2),(196,p 0xf9ec58f628cae5a0e29062241483c618830c2),(131,p 0xf9ec58f628cae5a0e290622394834618830c2),(261,p 0xf9ec58f628cae5a0e290622394834518828c2),(523,p 0x18c61544841c294a1c318818c2),(196,p 0x4a52)] ?_
  decide +kernel

theorem step13481 : Forces 16 158 13 [1,3,0,10,0,11,6,0,0,9,0,12,8,5,2] [] Required := by
  refine priced 6 [(1,p 0x6cc5a8baa4a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step7810 : Forces 16 158 12 [1,3,0,10,0,11,6,0,0,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step13475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13476⟩, True.intro⟩, step13477⟩, True.intro⟩, True.intro⟩, step13478⟩, step13479⟩, True.intro⟩, step13480⟩, step13481⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7811 : Forces 16 158 12 [1,3,0,10,0,0,6,11,0,9,0,0,8,5,2] [] Required := by
  refine priced 10005 [(233,p 0x1f7cf5a8c96940b49caa241483c618830c2),(465,p 0x1f7cd5a8b96940b49c9a239482c518828c2),(232,p 0x1f64b5a8b94940949c89e294824418820c2),(233,p 0x1f64b5a8a94940949c89e294824418820c2)] ?_
  decide +kernel

theorem step13482 : Forces 16 158 13 [1,3,0,10,0,0,6,0,11,9,0,0,8,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f7cf5a862d25cb41caa6394834618830c2),(4,p 0x1f7cd5a862d25ca41c9a2394834518828c2),(4,p 0x1f64b5a85ad254941c89e294824418820c2),(2,p 0x325ad621081a294a1c318818c2)] ?_
  decide +kernel

theorem step13483 : Forces 16 158 13 [1,3,12,10,0,0,6,0,11,9,0,0,8,5,2] [] Required := by
  refine collision 1 3 12 15 15 ?_
  decide +kernel

theorem step13484 : Forces 16 158 13 [1,3,0,10,12,0,6,0,11,9,0,0,8,5,2] [] Required := by
  refine priced 10004 [(167,p 0xfbe7ad43d69325a0e5ca31449883c718838c2),(166,p 0xfbe6ad431692e5a0e4c831439882c518828c2),(167,p 0xfbe6ad431692e520e4c831439882c518828c2),(500,p 0xfb662d42d692a520e44731439882c518828c2)] ?_
  decide +kernel

theorem step20392 : Forces 16 158 15 [1,3,0,10,0,12,6,0,11,9,0,0,8,5,2] [14] Required := by
  refine priced 118 [(4,p 0xfbe7ad431692e5a0e290626394834618830c2),(4,p 0xfbe6ad431692e520e250622394834518828c2),(4,p 0xfb25ad42d692a4a0e21061e294824418820c2),(2,p 0xc96b588420294a1c318818c2)] ?_
  decide +kernel

theorem step20393 : Forces 16 158 15 [1,3,14,10,0,12,6,0,11,9,0,0,8,5,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step20394 : Forces 16 158 15 [1,3,0,10,14,12,6,0,11,9,0,0,8,5,2] [] Required := by
  refine priced 51 [(2,p 0x7df3d6a1cb4972d0714830941442083c718838c2),(1,p 0x3ef9ab50c5a4b94838a418420a2c518828c2),(2,p 0x1f64b5a85ad254941c420c24418820c2)] ?_
  decide +kernel

theorem step20395 : Forces 16 158 15 [1,3,0,10,0,12,6,14,11,9,0,0,8,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step24294 : Forces 16 158 17 [1,3,0,10,0,12,6,0,11,9,14,0,8,5,2] [16] Required := by
  refine priced 118 [(4,p 0x7cf62c7b1431892e5a0e290626394834618830c2),(4,p 0x7cf62c6b1431892e520e250622394834518828c2),(4,p 0x1f318b2a4a0e21061e294824418820c2),(2,p 0x18c608420294a1c318818c2)] ?_
  decide +kernel

theorem step24295 : Forces 16 158 17 [1,3,16,10,0,12,6,0,11,9,14,0,8,5,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step24296 : Forces 16 158 17 [1,3,0,10,16,12,6,0,11,9,14,0,8,5,2] [] Required := by
  refine collision 4 7 8 11 34 ?_
  decide +kernel

theorem step24297 : Forces 16 158 17 [1,3,0,10,0,12,6,16,11,9,14,0,8,5,2] [] Required := by
  refine collision 5 8 8 11 34 ?_
  decide +kernel

theorem step24298 : Forces 16 158 17 [1,3,0,10,0,12,6,0,11,9,14,16,8,5,2] [] Required := by
  refine priced 118 [(4,p 0x2e5a0e290626394834618830c2),(4,p 0x2e520e250622394834518828c2),(4,p 0x2a4a0e21061e294824418820c2),(2,p 0x8420294a1c318818c2)] ?_
  decide +kernel

theorem step22471 : Forces 16 158 16 [1,3,0,10,0,12,6,0,11,9,14,0,8,5,2] [] Required := by
  refine splitGap ?_ step24294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step24295⟩, True.intro⟩, step24296⟩, True.intro⟩, True.intro⟩, step24297⟩, True.intro⟩, True.intro⟩, True.intro⟩, step24298⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20396 : Forces 16 158 15 [1,3,0,10,0,12,6,0,11,9,14,0,8,5,2] [] Required := by
  refine advance 12 15 ?_ step22471
  decide +kernel

theorem step20397 : Forces 16 158 15 [1,3,0,10,0,12,6,0,11,9,0,14,8,5,2] [] Required := by
  refine priced 40 [(1,p 0x3e6ad431692a520e25061e39482c518828c2),(1,p 0x3e6ad431692a520e25061e39482c418820c2),(4,p 0x365ad42d692a4a0e21061e314824418820c2),(4,p 0x294a)] ?_
  decide +kernel

theorem step18130 : Forces 16 158 14 [1,3,0,10,0,12,6,0,11,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step20392 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20393⟩, True.intro⟩, step20394⟩, True.intro⟩, True.intro⟩, step20395⟩, True.intro⟩, True.intro⟩, step20396⟩, step20397⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13485 : Forces 16 158 13 [1,3,0,10,0,12,6,0,11,9,0,0,8,5,2] [] Required := by
  refine advance 12 14 ?_ step18130
  decide +kernel

theorem step13486 : Forces 16 158 13 [1,3,0,10,0,0,6,12,11,9,0,0,8,5,2] [] Required := by
  refine priced 9996 [(370,p 0xfbe72d4316916b40b59caa641482c518828c2),(1111,p 0x3ec96b50b5a489e294824418820c2),(741,p 0xb5ac294a)] ?_
  decide +kernel

theorem step20398 : Forces 16 158 15 [1,3,0,10,0,0,6,0,11,9,12,0,8,5,2] [14] Required := by
  refine priced 118 [(4,p 0xf9ec58f62863125cb41caa6394834618830c2),(4,p 0xf9ec58d62863125ca41c9a2394834518828c2),(4,p 0x3e631654941c89e294824418820c2),(2,p 0x631821081a294a1c318818c2)] ?_
  decide +kernel

theorem step20399 : Forces 16 158 15 [1,3,14,10,0,0,6,0,11,9,12,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x631821081a294a)] ?_
  decide +kernel

theorem step20400 : Forces 16 158 15 [1,3,0,10,14,0,6,0,11,9,12,0,8,5,2] [] Required := by
  refine priced 9999 [(476,p 0x3e7b16358a2e520e4c831439882c518828c2),(476,p 0x3e7b16358a2e520e4c731439882c518828c2),(477,p 0x631844841c398c1c318818c2),(952,p 0x318c)] ?_
  decide +kernel

theorem step20401 : Forces 16 158 15 [1,3,0,10,0,14,6,0,11,9,12,0,8,5,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step20402 : Forces 16 158 15 [1,3,0,10,0,0,6,14,11,9,12,0,8,5,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step20403 : Forces 16 158 15 [1,3,0,10,0,0,6,0,11,9,12,14,8,5,2] [] Required := by
  refine priced 118 [(4,p 0x5cb41caa6394834618830c2),(4,p 0x5ca41c9a2394834518828c2),(4,p 0x54941c89e294824418820c2),(2,p 0x21081a294a1c318818c2)] ?_
  decide +kernel

theorem step18131 : Forces 16 158 14 [1,3,0,10,0,0,6,0,11,9,12,0,8,5,2] [] Required := by
  refine splitGap ?_ step20398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20399⟩, True.intro⟩, step20400⟩, step20401⟩, True.intro⟩, step20402⟩, True.intro⟩, True.intro⟩, True.intro⟩, step20403⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13487 : Forces 16 158 13 [1,3,0,10,0,0,6,0,11,9,12,0,8,5,2] [] Required := by
  refine advance 12 14 ?_ step18131
  decide +kernel

theorem step13488 : Forces 16 158 13 [1,3,0,10,0,0,6,0,11,9,0,12,8,5,2] [] Required := by
  refine collision 8 10 11 13 20 ?_
  decide +kernel

theorem step7812 : Forces 16 158 12 [1,3,0,10,0,0,6,0,11,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step13482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13483⟩, True.intro⟩, step13484⟩, step13485⟩, True.intro⟩, step13486⟩, True.intro⟩, True.intro⟩, step13487⟩, step13488⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13489 : Forces 16 158 13 [1,3,0,10,0,0,6,0,0,9,11,0,8,5,2] [12] Required := by
  refine priced 118 [(4,p 0x1f3d8b1ec5195cb41caa6394834618830c2),(4,p 0x1f3d8b1ac5195ca41c9a2394834518828c2),(4,p 0xf98c59754941c89e294824418820c2),(2,p 0x18c61321081a294a1c318818c2)] ?_
  decide +kernel

theorem step13490 : Forces 16 158 13 [1,3,12,10,0,0,6,0,0,9,11,0,8,5,2] [] Required := by
  refine collision 1 3 12 15 15 ?_
  decide +kernel

theorem step13491 : Forces 16 158 13 [1,3,0,10,12,0,6,0,0,9,11,0,8,5,2] [] Required := by
  refine priced 21 [(1,p 0xf9ec58f628cae5a0e548314418834618830c2),(1,p 0xf9cc58c628bae520e44731439882c518828c2)] ?_
  decide +kernel

theorem step13492 : Forces 16 158 13 [1,3,0,10,0,12,6,0,0,9,11,0,8,5,2] [] Required := by
  refine priced 10002 [(131,p 0xf9ec58f628dae5a0e29062241483c618830c2),(196,p 0xf9ec58f628cae5a0e29062241483c618830c2),(131,p 0xf9ec58f628cae5a0e290622394834618830c2),(261,p 0xf9ec58f628cae5a0e290622394834518828c2),(523,p 0x18c61544841c294a1c318818c2),(196,p 0x4a52)] ?_
  decide +kernel

theorem step13493 : Forces 16 158 13 [1,3,0,10,0,0,6,12,0,9,11,0,8,5,2] [] Required := by
  refine priced 25 [(2,p 0xf9ec58d628b96940a49c9a239482c518828c2),(1,p 0x7cc62cb94940949c89e294824418820c2),(1,p 0x4a523c529418c6)] ?_
  decide +kernel

theorem step20404 : Forces 16 158 15 [1,3,0,10,0,0,6,0,12,9,11,0,8,5,2] [14] Required := by
  refine priced 118 [(4,p 0xf9ec58f62863125cb41caa6394834618830c2),(4,p 0xf9ec58d62863125ca41c9a2394834518828c2),(4,p 0x3e631654941c89e294824418820c2),(2,p 0x631821081a294a1c318818c2)] ?_
  decide +kernel

theorem step20405 : Forces 16 158 15 [1,3,14,10,0,0,6,0,12,9,11,0,8,5,2] [] Required := by
  refine priced 1 [(1,p 0x631821081a294a)] ?_
  decide +kernel

theorem step20406 : Forces 16 158 15 [1,3,0,10,14,0,6,0,12,9,11,0,8,5,2] [] Required := by
  refine priced 9999 [(476,p 0x3e7b16358a2e520e4c831439882c518828c2),(476,p 0x3e7b16358a2e520e4c731439882c518828c2),(477,p 0x631844841c398c1c318818c2),(952,p 0x318c)] ?_
  decide +kernel

theorem step20407 : Forces 16 158 15 [1,3,0,10,0,14,6,0,12,9,11,0,8,5,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step20408 : Forces 16 158 15 [1,3,0,10,0,0,6,14,12,9,11,0,8,5,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step20409 : Forces 16 158 15 [1,3,0,10,0,0,6,0,12,9,11,14,8,5,2] [] Required := by
  refine priced 118 [(4,p 0x5cb41caa6394834618830c2),(4,p 0x5ca41c9a2394834518828c2),(4,p 0x54941c89e294824418820c2),(2,p 0x21081a294a1c318818c2)] ?_
  decide +kernel

theorem step18132 : Forces 16 158 14 [1,3,0,10,0,0,6,0,12,9,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step20404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20405⟩, True.intro⟩, step20406⟩, step20407⟩, True.intro⟩, step20408⟩, True.intro⟩, True.intro⟩, True.intro⟩, step20409⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13494 : Forces 16 158 13 [1,3,0,10,0,0,6,0,12,9,11,0,8,5,2] [] Required := by
  refine advance 12 14 ?_ step18132
  decide +kernel

theorem step13495 : Forces 16 158 13 [1,3,0,10,0,0,6,0,0,9,11,12,8,5,2] [] Required := by
  refine collision 9 11 11 13 20 ?_
  decide +kernel

theorem step7813 : Forces 16 158 12 [1,3,0,10,0,0,6,0,0,9,11,0,8,5,2] [] Required := by
  refine splitGap ?_ step13489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step13490⟩, True.intro⟩, step13491⟩, step13492⟩, True.intro⟩, step13493⟩, step13494⟩, True.intro⟩, True.intro⟩, step13495⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7814 : Forces 16 158 12 [1,3,0,10,0,0,6,0,0,9,0,11,8,5,2] [] Required := by
  refine priced 10003 [(357,p 0xf9cb51754a41c89e39482c418820c2),(1072,p 0xd98b51754a41c89e39482c418820c2)] ?_
  decide +kernel

theorem step3509 : Forces 16 158 11 [1,3,0,10,0,0,6,0,0,9,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step7807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step7808⟩, True.intro⟩, step7809⟩, step7810⟩, True.intro⟩, step7811⟩, step7812⟩, True.intro⟩, step7813⟩, step7814⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure16L158
