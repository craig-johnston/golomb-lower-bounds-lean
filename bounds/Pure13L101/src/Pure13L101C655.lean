import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step119291 : Forces 13 101 11 [1,7,0,4,9,0,0,6,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step119292 : Forces 13 101 11 [1,7,10,4,9,0,0,6,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step189705 : Forces 13 101 12 [1,7,0,4,9,10,0,6,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step189706 : Forces 13 101 12 [1,7,11,4,9,10,0,6,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step277397 : Forces 13 101 13 [1,7,0,4,9,10,11,6,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step277398 : Forces 13 101 13 [1,7,12,4,9,10,11,6,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step277399 : Forces 13 101 13 [1,7,0,4,9,10,11,6,12,0,2,3] [] Required := by
  refine priced 9995 [(312,p 0xc98a48c5205a8e34618830c2),(313,p 0xc98a48c5205a8e34518828c2),(312,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step277400 : Forces 13 101 13 [1,7,0,4,9,10,11,6,0,12,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step189707 : Forces 13 101 12 [1,7,0,4,9,10,11,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step277397 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277398⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277399⟩, step277400⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277401 : Forces 13 101 13 [1,7,0,4,9,10,0,6,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step277402 : Forces 13 101 13 [1,7,12,4,9,10,0,6,11,0,2,3] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step277403 : Forces 13 101 13 [1,7,0,4,9,10,12,6,11,0,2,3] [] Required := by
  refine priced 9995 [(312,p 0xc98a48c5205a8e34618830c2),(313,p 0xc98a48c5205a8e34518828c2),(312,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step277404 : Forces 13 101 13 [1,7,0,4,9,10,0,6,11,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step189708 : Forces 13 101 12 [1,7,0,4,9,10,0,6,11,0,2,3] [] Required := by
  refine splitGap ?_ step277401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277402⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277403⟩, True.intro⟩, True.intro⟩, step277404⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189709 : Forces 13 101 12 [1,7,0,4,9,10,0,6,0,11,2,3] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step119293 : Forces 13 101 11 [1,7,0,4,9,10,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step189705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189706⟩, True.intro⟩, True.intro⟩, True.intro⟩, step189707⟩, True.intro⟩, step189708⟩, step189709⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189710 : Forces 13 101 12 [1,7,0,4,9,0,10,6,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step189711 : Forces 13 101 12 [1,7,11,4,9,0,10,6,0,0,2,3] [] Required := by
  refine priced 3 [(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step277405 : Forces 13 101 13 [1,7,0,4,9,11,10,6,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step277406 : Forces 13 101 13 [1,7,12,4,9,11,10,6,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step277407 : Forces 13 101 13 [1,7,0,4,9,11,10,6,12,0,2,3] [] Required := by
  refine priced 9995 [(312,p 0xc98a48c5205a8e34618830c2),(313,p 0xc98a48c5205a8e34518828c2),(312,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step435161 : Forces 13 101 16 [1,7,0,4,9,11,10,6,0,12,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step435162 : Forces 13 101 16 [1,7,15,4,9,11,10,6,0,12,2,3] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step435163 : Forces 13 101 16 [1,7,0,4,9,11,10,6,15,12,2,3] [] Required := by
  refine collision 5 8 8 10 27 ?_
  decide +kernel

theorem step410664 : Forces 13 101 15 [1,7,0,4,9,11,10,6,0,12,2,3] [] Required := by
  refine splitGap ?_ step435161 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435162⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435163⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362163 : Forces 13 101 14 [1,7,0,4,9,11,10,6,0,12,2,3] [] Required := by
  refine advance 9 11 ?_ step410664
  decide +kernel

theorem step277408 : Forces 13 101 13 [1,7,0,4,9,11,10,6,0,12,2,3] [] Required := by
  refine advance 3 5 ?_ step362163
  decide +kernel

theorem step189712 : Forces 13 101 12 [1,7,0,4,9,11,10,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step277405 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277406⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277407⟩, step277408⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277409 : Forces 13 101 13 [1,7,0,4,9,0,10,6,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step277410 : Forces 13 101 13 [1,7,12,4,9,0,10,6,11,0,2,3] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step277411 : Forces 13 101 13 [1,7,0,4,9,12,10,6,11,0,2,3] [] Required := by
  refine priced 9995 [(312,p 0xc98a48c5205a8e34618830c2),(313,p 0xc98a48c5205a8e34518828c2),(312,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step277412 : Forces 13 101 13 [1,7,0,4,9,0,10,6,11,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step189713 : Forces 13 101 12 [1,7,0,4,9,0,10,6,11,0,2,3] [] Required := by
  refine splitGap ?_ step277409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277410⟩, True.intro⟩, True.intro⟩, step277411⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277412⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189714 : Forces 13 101 12 [1,7,0,4,9,0,10,6,0,11,2,3] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step119294 : Forces 13 101 11 [1,7,0,4,9,0,10,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step189710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189711⟩, True.intro⟩, True.intro⟩, step189712⟩, True.intro⟩, True.intro⟩, step189713⟩, step189714⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189715 : Forces 13 101 12 [1,7,0,4,9,0,0,6,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step189716 : Forces 13 101 12 [1,7,11,4,9,0,0,6,10,0,2,3] [] Required := by
  refine priced 9999 [(667,p 0x19314918a4134c83143988),(666,p 0xc98a4934473143188)] ?_
  decide +kernel

theorem step277413 : Forces 13 101 13 [1,7,0,4,9,11,0,6,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step277414 : Forces 13 101 13 [1,7,12,4,9,11,0,6,10,0,2,3] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step277415 : Forces 13 101 13 [1,7,0,4,9,11,12,6,10,0,2,3] [] Required := by
  refine priced 9995 [(312,p 0xc98a48c5205a8e34618830c2),(313,p 0xc98a48c5205a8e34518828c2),(312,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step277416 : Forces 13 101 13 [1,7,0,4,9,11,0,6,10,12,2,3] [] Required := by
  refine collision 3 6 8 11 24 ?_
  decide +kernel

theorem step189717 : Forces 13 101 12 [1,7,0,4,9,11,0,6,10,0,2,3] [] Required := by
  refine splitGap ?_ step277413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277414⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277415⟩, True.intro⟩, True.intro⟩, step277416⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277417 : Forces 13 101 13 [1,7,0,4,9,0,11,6,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step277418 : Forces 13 101 13 [1,7,12,4,9,0,11,6,10,0,2,3] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step277419 : Forces 13 101 13 [1,7,0,4,9,12,11,6,10,0,2,3] [] Required := by
  refine priced 9995 [(312,p 0xc98a48c5205a8e34618830c2),(313,p 0xc98a48c5205a8e34518828c2),(312,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step277420 : Forces 13 101 13 [1,7,0,4,9,0,11,6,10,12,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step189718 : Forces 13 101 12 [1,7,0,4,9,0,11,6,10,0,2,3] [] Required := by
  refine splitGap ?_ step277417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277418⟩, True.intro⟩, True.intro⟩, step277419⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277420⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189719 : Forces 13 101 12 [1,7,0,4,9,0,0,6,10,11,2,3] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step119295 : Forces 13 101 11 [1,7,0,4,9,0,0,6,10,0,2,3] [] Required := by
  refine splitGap ?_ step189715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189716⟩, True.intro⟩, True.intro⟩, step189717⟩, step189718⟩, True.intro⟩, True.intro⟩, step189719⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189720 : Forces 13 101 12 [1,7,0,4,9,0,0,6,0,10,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step189721 : Forces 13 101 12 [1,7,11,4,9,0,0,6,0,10,2,3] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step410665 : Forces 13 101 15 [1,7,0,4,9,11,0,6,0,10,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step410666 : Forces 13 101 15 [1,7,14,4,9,11,0,6,0,10,2,3] [] Required := by
  refine priced 9 [(1,p 0x3262504c839839ca),(3,p 0x39ce)] ?_
  decide +kernel

theorem step410667 : Forces 13 101 15 [1,7,0,4,9,11,14,6,0,10,2,3] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step410668 : Forces 13 101 15 [1,7,0,4,9,11,0,6,14,10,2,3] [] Required := by
  refine collision 3 6 8 10 24 ?_
  decide +kernel

theorem step362164 : Forces 13 101 14 [1,7,0,4,9,11,0,6,0,10,2,3] [] Required := by
  refine splitGap ?_ step410665 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410666⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410667⟩, True.intro⟩, step410668⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277421 : Forces 13 101 13 [1,7,0,4,9,11,0,6,0,10,2,3] [] Required := by
  refine advance 3 5 ?_ step362164
  decide +kernel

theorem step189722 : Forces 13 101 12 [1,7,0,4,9,11,0,6,0,10,2,3] [] Required := by
  refine advance 9 11 ?_ step277421
  decide +kernel

theorem step189723 : Forces 13 101 12 [1,7,0,4,9,0,11,6,0,10,2,3] [] Required := by
  refine priced 1 [(1,p 0x12948631818c6)] ?_
  decide +kernel

theorem step189724 : Forces 13 101 12 [1,7,0,4,9,0,0,6,11,10,2,3] [] Required := by
  refine priced 6 [(1,p 0x13447314318824418820c2)] ?_
  decide +kernel

theorem step119296 : Forces 13 101 11 [1,7,0,4,9,0,0,6,0,10,2,3] [] Required := by
  refine splitGap ?_ step189720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189721⟩, True.intro⟩, True.intro⟩, step189722⟩, step189723⟩, True.intro⟩, step189724⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64787 : Forces 13 101 10 [1,7,0,4,9,0,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step119291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119292⟩, True.intro⟩, True.intro⟩, step119293⟩, step119294⟩, True.intro⟩, step119295⟩, step119296⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119297 : Forces 13 101 11 [1,7,0,4,0,9,0,6,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step189725 : Forces 13 101 12 [1,7,10,4,0,9,0,6,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step189726 : Forces 13 101 12 [1,7,10,4,11,9,0,6,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step189727 : Forces 13 101 12 [1,7,10,4,0,9,11,6,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step189728 : Forces 13 101 12 [1,7,10,4,0,9,0,6,11,0,2,3] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step189729 : Forces 13 101 12 [1,7,10,4,0,9,0,6,0,11,2,3] [] Required := by
  refine priced 4 [(1,p 0xb92941120e61a3148)] ?_
  decide +kernel

theorem step119298 : Forces 13 101 11 [1,7,10,4,0,9,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step189725 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step189726⟩, True.intro⟩, step189727⟩, True.intro⟩, step189728⟩, step189729⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189730 : Forces 13 101 12 [1,7,0,4,10,9,0,6,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step189731 : Forces 13 101 12 [1,7,11,4,10,9,0,6,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step277422 : Forces 13 101 13 [1,7,0,4,10,9,11,6,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step277423 : Forces 13 101 13 [1,7,12,4,10,9,11,6,0,0,2,3] [] Required := by
  refine collision 2 5 5 8 26 ?_
  decide +kernel

theorem step277424 : Forces 13 101 13 [1,7,0,4,10,9,11,6,12,0,2,3] [] Required := by
  refine priced 20 [(1,p 0xc98a48c5205a8e34518828c2),(1,p 0x64c524629034518828c2)] ?_
  decide +kernel

theorem step277425 : Forces 13 101 13 [1,7,0,4,10,9,11,6,0,12,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step189732 : Forces 13 101 12 [1,7,0,4,10,9,11,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step277422 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277423⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277424⟩, step277425⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277426 : Forces 13 101 13 [1,7,0,4,10,9,0,6,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step277427 : Forces 13 101 13 [1,7,12,4,10,9,0,6,11,0,2,3] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step277428 : Forces 13 101 13 [1,7,0,4,10,9,12,6,11,0,2,3] [] Required := by
  refine priced 20 [(1,p 0xc98a48c5205a8e34518828c2),(1,p 0x64c524629034518828c2)] ?_
  decide +kernel

theorem step277429 : Forces 13 101 13 [1,7,0,4,10,9,0,6,11,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step189733 : Forces 13 101 12 [1,7,0,4,10,9,0,6,11,0,2,3] [] Required := by
  refine splitGap ?_ step277426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277427⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277428⟩, True.intro⟩, True.intro⟩, step277429⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277430 : Forces 13 101 13 [1,7,0,4,10,9,0,6,0,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step277431 : Forces 13 101 13 [1,7,12,4,10,9,0,6,0,11,2,3] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step435164 : Forces 13 101 16 [1,7,0,4,10,9,12,6,0,11,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step435165 : Forces 13 101 16 [1,7,15,4,10,9,12,6,0,11,2,3] [] Required := by
  refine collision 0 4 5 8 27 ?_
  decide +kernel

theorem step435166 : Forces 13 101 16 [1,7,0,4,10,9,12,6,15,11,2,3] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step410669 : Forces 13 101 15 [1,7,0,4,10,9,12,6,0,11,2,3] [] Required := by
  refine splitGap ?_ step435164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435165⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435166⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362165 : Forces 13 101 14 [1,7,0,4,10,9,12,6,0,11,2,3] [] Required := by
  refine advance 3 5 ?_ step410669
  decide +kernel

theorem step277432 : Forces 13 101 13 [1,7,0,4,10,9,12,6,0,11,2,3] [] Required := by
  refine advance 9 11 ?_ step362165
  decide +kernel

theorem step277433 : Forces 13 101 13 [1,7,0,4,10,9,0,6,12,11,2,3] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step189734 : Forces 13 101 12 [1,7,0,4,10,9,0,6,0,11,2,3] [] Required := by
  refine splitGap ?_ step277430 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277431⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277432⟩, True.intro⟩, step277433⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119299 : Forces 13 101 11 [1,7,0,4,10,9,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step189730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189731⟩, True.intro⟩, True.intro⟩, True.intro⟩, step189732⟩, True.intro⟩, step189733⟩, step189734⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189735 : Forces 13 101 12 [1,7,0,4,0,9,10,6,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step189736 : Forces 13 101 12 [1,7,11,4,0,9,10,6,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step277434 : Forces 13 101 13 [1,7,0,4,11,9,10,6,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step277435 : Forces 13 101 13 [1,7,12,4,11,9,10,6,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step362166 : Forces 13 101 14 [1,7,0,4,11,9,10,6,12,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step362167 : Forces 13 101 14 [1,7,13,4,11,9,10,6,12,0,2,3] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step362168 : Forces 13 101 14 [1,7,0,4,11,9,10,6,12,13,2,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step277436 : Forces 13 101 13 [1,7,0,4,11,9,10,6,12,0,2,3] [] Required := by
  refine splitGap ?_ step362166 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362167⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362168⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step362169 : Forces 13 101 14 [1,7,0,4,11,9,10,6,0,12,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step362170 : Forces 13 101 14 [1,7,13,4,11,9,10,6,0,12,2,3] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step362171 : Forces 13 101 14 [1,7,0,4,11,9,10,6,13,12,2,3] [] Required := by
  refine collision 4 7 8 12 30 ?_
  decide +kernel

theorem step277437 : Forces 13 101 13 [1,7,0,4,11,9,10,6,0,12,2,3] [] Required := by
  refine splitGap ?_ step362169 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362170⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362171⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189737 : Forces 13 101 12 [1,7,0,4,11,9,10,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step277434 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277435⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277436⟩, step277437⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277438 : Forces 13 101 13 [1,7,0,4,0,9,10,6,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step277439 : Forces 13 101 13 [1,7,12,4,0,9,10,6,11,0,2,3] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step277440 : Forces 13 101 13 [1,7,0,4,12,9,10,6,11,0,2,3] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step277441 : Forces 13 101 13 [1,7,0,4,0,9,10,6,11,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step189738 : Forces 13 101 12 [1,7,0,4,0,9,10,6,11,0,2,3] [] Required := by
  refine splitGap ?_ step277438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277439⟩, True.intro⟩, step277440⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277441⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189739 : Forces 13 101 12 [1,7,0,4,0,9,10,6,0,11,2,3] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step119300 : Forces 13 101 11 [1,7,0,4,0,9,10,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step189735 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189736⟩, True.intro⟩, step189737⟩, True.intro⟩, True.intro⟩, True.intro⟩, step189738⟩, step189739⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189740 : Forces 13 101 12 [1,7,0,4,0,9,0,6,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step277442 : Forces 13 101 13 [1,7,11,4,0,9,0,6,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step277443 : Forces 13 101 13 [1,7,11,4,12,9,0,6,10,0,2,3] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step277444 : Forces 13 101 13 [1,7,11,4,0,9,12,6,10,0,2,3] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step277445 : Forces 13 101 13 [1,7,11,4,0,9,0,6,10,12,2,3] [] Required := by
  refine collision 1 4 8 10 22 ?_
  decide +kernel

theorem step189741 : Forces 13 101 12 [1,7,11,4,0,9,0,6,10,0,2,3] [] Required := by
  refine splitGap ?_ step277442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277443⟩, True.intro⟩, step277444⟩, True.intro⟩, True.intro⟩, step277445⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277446 : Forces 13 101 13 [1,7,0,4,11,9,0,6,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step277447 : Forces 13 101 13 [1,7,12,4,11,9,0,6,10,0,2,3] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step362172 : Forces 13 101 14 [1,7,0,4,11,9,12,6,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step362173 : Forces 13 101 14 [1,7,13,4,11,9,12,6,10,0,2,3] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step362174 : Forces 13 101 14 [1,7,0,4,11,9,12,6,10,13,2,3] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step277448 : Forces 13 101 13 [1,7,0,4,11,9,12,6,10,0,2,3] [] Required := by
  refine splitGap ?_ step362172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362173⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362174⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277449 : Forces 13 101 13 [1,7,0,4,11,9,0,6,10,12,2,3] [] Required := by
  refine collision 3 6 8 11 24 ?_
  decide +kernel

theorem step189742 : Forces 13 101 12 [1,7,0,4,11,9,0,6,10,0,2,3] [] Required := by
  refine splitGap ?_ step277446 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277447⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277448⟩, True.intro⟩, True.intro⟩, step277449⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277450 : Forces 13 101 13 [1,7,0,4,0,9,11,6,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step277451 : Forces 13 101 13 [1,7,12,4,0,9,11,6,10,0,2,3] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step277452 : Forces 13 101 13 [1,7,0,4,12,9,11,6,10,0,2,3] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step277453 : Forces 13 101 13 [1,7,0,4,0,9,11,6,10,12,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step189743 : Forces 13 101 12 [1,7,0,4,0,9,11,6,10,0,2,3] [] Required := by
  refine splitGap ?_ step277450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277451⟩, True.intro⟩, step277452⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277453⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189744 : Forces 13 101 12 [1,7,0,4,0,9,0,6,10,11,2,3] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step119301 : Forces 13 101 11 [1,7,0,4,0,9,0,6,10,0,2,3] [] Required := by
  refine splitGap ?_ step189740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189741⟩, True.intro⟩, step189742⟩, True.intro⟩, step189743⟩, True.intro⟩, True.intro⟩, step189744⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189745 : Forces 13 101 12 [1,7,0,4,0,9,0,6,0,10,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step189746 : Forces 13 101 12 [1,7,11,4,0,9,0,6,0,10,2,3] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step189747 : Forces 13 101 12 [1,7,0,4,11,9,0,6,0,10,2,3] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step362175 : Forces 13 101 14 [1,7,0,4,0,9,11,6,0,10,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step362176 : Forces 13 101 14 [1,7,13,4,0,9,11,6,0,10,2,3] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step362177 : Forces 13 101 14 [1,7,0,4,13,9,11,6,0,10,2,3] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step410670 : Forces 13 101 15 [1,7,0,4,0,9,11,6,13,10,2,3] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step410671 : Forces 13 101 15 [1,7,14,4,0,9,11,6,13,10,2,3] [] Required := by
  refine collision 1 4 8 11 25 ?_
  decide +kernel

theorem step410672 : Forces 13 101 15 [1,7,0,4,14,9,11,6,13,10,2,3] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step362178 : Forces 13 101 14 [1,7,0,4,0,9,11,6,13,10,2,3] [] Required := by
  refine splitGap ?_ step410670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410671⟩, True.intro⟩, step410672⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277454 : Forces 13 101 13 [1,7,0,4,0,9,11,6,0,10,2,3] [] Required := by
  refine splitGap ?_ step362175 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362176⟩, True.intro⟩, step362177⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362178⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189748 : Forces 13 101 12 [1,7,0,4,0,9,11,6,0,10,2,3] [] Required := by
  refine advance 9 11 ?_ step277454
  decide +kernel

theorem step189749 : Forces 13 101 12 [1,7,0,4,0,9,0,6,11,10,2,3] [] Required := by
  refine priced 10003 [(1429,p 0x1320e61e31482c418820c2),(1428,p 0x739c294a)] ?_
  decide +kernel

theorem step119302 : Forces 13 101 11 [1,7,0,4,0,9,0,6,0,10,2,3] [] Required := by
  refine splitGap ?_ step189745 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189746⟩, True.intro⟩, step189747⟩, True.intro⟩, step189748⟩, True.intro⟩, step189749⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64788 : Forces 13 101 10 [1,7,0,4,0,9,0,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step119297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119298⟩, True.intro⟩, step119299⟩, True.intro⟩, step119300⟩, True.intro⟩, step119301⟩, step119302⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119303 : Forces 13 101 11 [1,7,0,4,0,0,9,6,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step119304 : Forces 13 101 11 [1,7,10,4,0,0,9,6,0,0,2,3] [] Required := by
  refine priced 10000 [(1667,p 0x65325281293913452902946),(1666,p 0x194c94a07962948)] ?_
  decide +kernel

theorem step189750 : Forces 13 101 12 [1,7,0,4,10,0,9,6,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step189751 : Forces 13 101 12 [1,7,11,4,10,0,9,6,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step277455 : Forces 13 101 13 [1,7,0,4,10,11,9,6,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step277456 : Forces 13 101 13 [1,7,12,4,10,11,9,6,0,0,2,3] [] Required := by
  refine collision 2 5 5 8 26 ?_
  decide +kernel

theorem step277457 : Forces 13 101 13 [1,7,0,4,10,11,9,6,12,0,2,3] [] Required := by
  refine priced 20 [(1,p 0xc98a48c5205a8e34518828c2),(1,p 0x64c524629034518828c2)] ?_
  decide +kernel

theorem step277458 : Forces 13 101 13 [1,7,0,4,10,11,9,6,0,12,2,3] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step189752 : Forces 13 101 12 [1,7,0,4,10,11,9,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step277455 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277456⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277457⟩, step277458⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277459 : Forces 13 101 13 [1,7,0,4,10,0,9,6,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step277460 : Forces 13 101 13 [1,7,12,4,10,0,9,6,11,0,2,3] [] Required := by
  refine collision 2 5 6 9 26 ?_
  decide +kernel

theorem step277461 : Forces 13 101 13 [1,7,0,4,10,12,9,6,11,0,2,3] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step277462 : Forces 13 101 13 [1,7,0,4,10,0,9,6,11,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step189753 : Forces 13 101 12 [1,7,0,4,10,0,9,6,11,0,2,3] [] Required := by
  refine splitGap ?_ step277459 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277460⟩, True.intro⟩, True.intro⟩, step277461⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277462⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277463 : Forces 13 101 13 [1,7,0,4,10,0,9,6,0,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step277464 : Forces 13 101 13 [1,7,12,4,10,0,9,6,0,11,2,3] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step449509 : Forces 13 101 18 [1,7,0,4,10,12,9,6,0,11,2,3] [17] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step449510 : Forces 13 101 18 [1,7,17,4,10,12,9,6,0,11,2,3] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step450584 : Forces 13 101 19 [1,7,0,4,10,12,9,6,17,11,2,3] [18] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step450585 : Forces 13 101 19 [1,7,18,4,10,12,9,6,17,11,2,3] [] Required := by
  refine collision 0 4 8 11 30 ?_
  decide +kernel

theorem step449511 : Forces 13 101 18 [1,7,0,4,10,12,9,6,17,11,2,3] [] Required := by
  refine splitGap ?_ step450584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450585⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step445562 : Forces 13 101 17 [1,7,0,4,10,12,9,6,0,11,2,3] [] Required := by
  refine splitGap ?_ step449509 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step449510⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449511⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step435167 : Forces 13 101 16 [1,7,0,4,10,12,9,6,0,11,2,3] [] Required := by
  refine advance 9 12 ?_ step445562
  decide +kernel

theorem step410673 : Forces 13 101 15 [1,7,0,4,10,12,9,6,0,11,2,3] [] Required := by
  refine advance 6 8 ?_ step435167
  decide +kernel

theorem step362179 : Forces 13 101 14 [1,7,0,4,10,12,9,6,0,11,2,3] [] Required := by
  refine advance 3 5 ?_ step410673
  decide +kernel

theorem step277465 : Forces 13 101 13 [1,7,0,4,10,12,9,6,0,11,2,3] [] Required := by
  refine advance 9 11 ?_ step362179
  decide +kernel

theorem step277466 : Forces 13 101 13 [1,7,0,4,10,0,9,6,12,11,2,3] [] Required := by
  refine priced 4999 [(345,p 0x4c8314418834518828c2),(172,p 0x44731439882c518828c2)] ?_
  decide +kernel

theorem step189754 : Forces 13 101 12 [1,7,0,4,10,0,9,6,0,11,2,3] [] Required := by
  refine splitGap ?_ step277463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277464⟩, True.intro⟩, True.intro⟩, step277465⟩, True.intro⟩, True.intro⟩, step277466⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119305 : Forces 13 101 11 [1,7,0,4,10,0,9,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step189750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189751⟩, True.intro⟩, True.intro⟩, step189752⟩, True.intro⟩, True.intro⟩, step189753⟩, step189754⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189755 : Forces 13 101 12 [1,7,0,4,0,10,9,6,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step189756 : Forces 13 101 12 [1,7,11,4,0,10,9,6,0,0,2,3] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step189757 : Forces 13 101 12 [1,7,0,4,11,10,9,6,0,0,2,3] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step277467 : Forces 13 101 13 [1,7,0,4,0,10,9,6,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step277468 : Forces 13 101 13 [1,7,12,4,0,10,9,6,11,0,2,3] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step277469 : Forces 13 101 13 [1,7,0,4,12,10,9,6,11,0,2,3] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step277470 : Forces 13 101 13 [1,7,0,4,0,10,9,6,11,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step189758 : Forces 13 101 12 [1,7,0,4,0,10,9,6,11,0,2,3] [] Required := by
  refine splitGap ?_ step277467 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277468⟩, True.intro⟩, step277469⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277470⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277471 : Forces 13 101 13 [1,7,0,4,0,10,9,6,0,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step277472 : Forces 13 101 13 [1,7,12,4,0,10,9,6,0,11,2,3] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step277473 : Forces 13 101 13 [1,7,0,4,12,10,9,6,0,11,2,3] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step277474 : Forces 13 101 13 [1,7,0,4,0,10,9,6,12,11,2,3] [] Required := by
  refine collision 5 8 8 11 25 ?_
  decide +kernel

theorem step189759 : Forces 13 101 12 [1,7,0,4,0,10,9,6,0,11,2,3] [] Required := by
  refine splitGap ?_ step277471 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277472⟩, True.intro⟩, step277473⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277474⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119306 : Forces 13 101 11 [1,7,0,4,0,10,9,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step189755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189756⟩, True.intro⟩, step189757⟩, True.intro⟩, True.intro⟩, True.intro⟩, step189758⟩, step189759⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189760 : Forces 13 101 12 [1,7,0,4,0,0,9,6,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step189761 : Forces 13 101 12 [1,7,11,4,0,0,9,6,10,0,2,3] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step189762 : Forces 13 101 12 [1,7,0,4,11,0,9,6,10,0,2,3] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step277475 : Forces 13 101 13 [1,7,0,4,0,11,9,6,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step277476 : Forces 13 101 13 [1,7,12,4,0,11,9,6,10,0,2,3] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step277477 : Forces 13 101 13 [1,7,0,4,12,11,9,6,10,0,2,3] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step277478 : Forces 13 101 13 [1,7,0,4,0,11,9,6,10,12,2,3] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step189763 : Forces 13 101 12 [1,7,0,4,0,11,9,6,10,0,2,3] [] Required := by
  refine splitGap ?_ step277475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277476⟩, True.intro⟩, step277477⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277478⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189764 : Forces 13 101 12 [1,7,0,4,0,0,9,6,10,11,2,3] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step119307 : Forces 13 101 11 [1,7,0,4,0,0,9,6,10,0,2,3] [] Required := by
  refine splitGap ?_ step189760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189761⟩, True.intro⟩, step189762⟩, step189763⟩, True.intro⟩, True.intro⟩, True.intro⟩, step189764⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119308 : Forces 13 101 11 [1,7,0,4,0,0,9,6,0,10,2,3] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step64789 : Forces 13 101 10 [1,7,0,4,0,0,9,6,0,0,2,3] [] Required := by
  refine splitGap ?_ step119303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119304⟩, True.intro⟩, step119305⟩, step119306⟩, True.intro⟩, True.intro⟩, step119307⟩, step119308⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119309 : Forces 13 101 11 [1,7,0,4,0,0,0,6,9,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step189765 : Forces 13 101 12 [1,7,10,4,0,0,0,6,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134d11ca40a51852882942),(1,p 0x1931492689e3148),(1,p 0x314a2279a2948)] ?_
  decide +kernel

theorem step189766 : Forces 13 101 12 [1,7,10,4,11,0,0,6,9,0,2,3] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step277479 : Forces 13 101 13 [1,7,10,4,0,11,0,6,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step277480 : Forces 13 101 13 [1,7,10,4,12,11,0,6,9,0,2,3] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step277481 : Forces 13 101 13 [1,7,10,4,0,11,12,6,9,0,2,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step277482 : Forces 13 101 13 [1,7,10,4,0,11,0,6,9,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step189767 : Forces 13 101 12 [1,7,10,4,0,11,0,6,9,0,2,3] [] Required := by
  refine splitGap ?_ step277479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277480⟩, True.intro⟩, step277481⟩, True.intro⟩, True.intro⟩, step277482⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189768 : Forces 13 101 12 [1,7,10,4,0,0,11,6,9,0,2,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step189769 : Forces 13 101 12 [1,7,10,4,0,0,0,6,9,11,2,3] [] Required := by
  refine collision 0 4 8 11 22 ?_
  decide +kernel

theorem step119310 : Forces 13 101 11 [1,7,10,4,0,0,0,6,9,0,2,3] [] Required := by
  refine splitGap ?_ step189765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step189766⟩, step189767⟩, step189768⟩, True.intro⟩, True.intro⟩, step189769⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189770 : Forces 13 101 12 [1,7,0,4,10,0,0,6,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step189771 : Forces 13 101 12 [1,7,11,4,10,0,0,6,9,0,2,3] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step277483 : Forces 13 101 13 [1,7,0,4,10,11,0,6,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step277484 : Forces 13 101 13 [1,7,12,4,10,11,0,6,9,0,2,3] [] Required := by
  refine priced 10000 [(741,p 0xc98a48c520992730939439c8),(370,p 0x64c52462904c939839ca)] ?_
  decide +kernel

theorem step277485 : Forces 13 101 13 [1,7,0,4,10,11,12,6,9,0,2,3] [] Required := by
  refine priced 20 [(1,p 0xc98a48c5205a8e34518828c2),(1,p 0x64c524629034518828c2)] ?_
  decide +kernel

theorem step277486 : Forces 13 101 13 [1,7,0,4,10,11,0,6,9,12,2,3] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step189772 : Forces 13 101 12 [1,7,0,4,10,11,0,6,9,0,2,3] [] Required := by
  refine splitGap ?_ step277483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277484⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277485⟩, True.intro⟩, True.intro⟩, step277486⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277487 : Forces 13 101 13 [1,7,0,4,10,0,11,6,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step277488 : Forces 13 101 13 [1,7,12,4,10,0,11,6,9,0,2,3] [] Required := by
  refine collision 2 5 6 9 26 ?_
  decide +kernel

theorem step277489 : Forces 13 101 13 [1,7,0,4,10,12,11,6,9,0,2,3] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step277490 : Forces 13 101 13 [1,7,0,4,10,0,11,6,9,12,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step189773 : Forces 13 101 12 [1,7,0,4,10,0,11,6,9,0,2,3] [] Required := by
  refine splitGap ?_ step277487 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277488⟩, True.intro⟩, True.intro⟩, step277489⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277490⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189774 : Forces 13 101 12 [1,7,0,4,10,0,0,6,9,11,2,3] [] Required := by
  refine priced 6 [(1,p 0x13447314318824418820c2)] ?_
  decide +kernel

theorem step119311 : Forces 13 101 11 [1,7,0,4,10,0,0,6,9,0,2,3] [] Required := by
  refine splitGap ?_ step189770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189771⟩, True.intro⟩, True.intro⟩, step189772⟩, step189773⟩, True.intro⟩, True.intro⟩, step189774⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189775 : Forces 13 101 12 [1,7,0,4,0,10,0,6,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step189776 : Forces 13 101 12 [1,7,11,4,0,10,0,6,9,0,2,3] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step189777 : Forces 13 101 12 [1,7,0,4,11,10,0,6,9,0,2,3] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step277491 : Forces 13 101 13 [1,7,0,4,0,10,11,6,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step362180 : Forces 13 101 14 [1,7,12,4,0,10,11,6,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step362181 : Forces 13 101 14 [1,7,12,4,13,10,11,6,9,0,2,3] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step362182 : Forces 13 101 14 [1,7,12,4,0,10,11,6,9,13,2,3] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step277492 : Forces 13 101 13 [1,7,12,4,0,10,11,6,9,0,2,3] [] Required := by
  refine splitGap ?_ step362180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362181⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362182⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277493 : Forces 13 101 13 [1,7,0,4,12,10,11,6,9,0,2,3] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step277494 : Forces 13 101 13 [1,7,0,4,0,10,11,6,9,12,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step189778 : Forces 13 101 12 [1,7,0,4,0,10,11,6,9,0,2,3] [] Required := by
  refine splitGap ?_ step277491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277492⟩, True.intro⟩, step277493⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277494⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189779 : Forces 13 101 12 [1,7,0,4,0,10,0,6,9,11,2,3] [] Required := by
  refine priced 10003 [(1429,p 0x1320e61e31482c418820c2),(1428,p 0x739c294a)] ?_
  decide +kernel

theorem step119312 : Forces 13 101 11 [1,7,0,4,0,10,0,6,9,0,2,3] [] Required := by
  refine splitGap ?_ step189775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189776⟩, True.intro⟩, step189777⟩, True.intro⟩, step189778⟩, True.intro⟩, True.intro⟩, step189779⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189780 : Forces 13 101 12 [1,7,0,4,0,0,10,6,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step189781 : Forces 13 101 12 [1,7,11,4,0,0,10,6,9,0,2,3] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step189782 : Forces 13 101 12 [1,7,0,4,11,0,10,6,9,0,2,3] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step277495 : Forces 13 101 13 [1,7,0,4,0,11,10,6,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step277496 : Forces 13 101 13 [1,7,12,4,0,11,10,6,9,0,2,3] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step277497 : Forces 13 101 13 [1,7,0,4,12,11,10,6,9,0,2,3] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step277498 : Forces 13 101 13 [1,7,0,4,0,11,10,6,9,12,2,3] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step189783 : Forces 13 101 12 [1,7,0,4,0,11,10,6,9,0,2,3] [] Required := by
  refine splitGap ?_ step277495 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277496⟩, True.intro⟩, step277497⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277498⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189784 : Forces 13 101 12 [1,7,0,4,0,0,10,6,9,11,2,3] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step119313 : Forces 13 101 11 [1,7,0,4,0,0,10,6,9,0,2,3] [] Required := by
  refine splitGap ?_ step189780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189781⟩, True.intro⟩, step189782⟩, step189783⟩, True.intro⟩, True.intro⟩, True.intro⟩, step189784⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119314 : Forces 13 101 11 [1,7,0,4,0,0,0,6,9,10,2,3] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step64790 : Forces 13 101 10 [1,7,0,4,0,0,0,6,9,0,2,3] [] Required := by
  refine splitGap ?_ step119309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119310⟩, True.intro⟩, step119311⟩, step119312⟩, step119313⟩, True.intro⟩, True.intro⟩, step119314⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
