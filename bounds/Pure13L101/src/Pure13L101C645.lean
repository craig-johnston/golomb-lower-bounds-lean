import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step64639 : Forces 13 101 10 [1,6,9,4,0,0,0,8,0,0,2,3] [] Required := by
  refine priced 10002 [(667,p 0x32c9894134cf18a40c51852882942),(666,p 0x65325282689a2948),(667,p 0x65325282279a2948)] ?_
  decide +kernel

theorem step119065 : Forces 13 101 11 [1,6,0,4,9,0,0,8,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step119066 : Forces 13 101 11 [1,6,10,4,9,0,0,8,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step189208 : Forces 13 101 12 [1,6,0,4,9,10,0,8,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step189209 : Forces 13 101 12 [1,6,11,4,9,10,0,8,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step189210 : Forces 13 101 12 [1,6,0,4,9,10,11,8,0,0,2,3] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step189211 : Forces 13 101 12 [1,6,0,4,9,10,0,8,11,0,2,3] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step189212 : Forces 13 101 12 [1,6,0,4,9,10,0,8,0,11,2,3] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step119067 : Forces 13 101 11 [1,6,0,4,9,10,0,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step189208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189209⟩, True.intro⟩, True.intro⟩, True.intro⟩, step189210⟩, True.intro⟩, step189211⟩, step189212⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189213 : Forces 13 101 12 [1,6,0,4,9,0,10,8,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step189214 : Forces 13 101 12 [1,6,11,4,9,0,10,8,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step276759 : Forces 13 101 13 [1,6,0,4,9,11,10,8,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step276760 : Forces 13 101 13 [1,6,12,4,9,11,10,8,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step276761 : Forces 13 101 13 [1,6,0,4,9,11,10,8,12,0,2,3] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step435068 : Forces 13 101 16 [1,6,0,4,9,11,10,8,0,12,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step435069 : Forces 13 101 16 [1,6,15,4,9,11,10,8,0,12,2,3] [] Required := by
  refine collision 1 3 5 7 21 ?_
  decide +kernel

theorem step435070 : Forces 13 101 16 [1,6,0,4,9,11,10,8,15,12,2,3] [] Required := by
  refine collision 5 8 8 11 29 ?_
  decide +kernel

theorem step410512 : Forces 13 101 15 [1,6,0,4,9,11,10,8,0,12,2,3] [] Required := by
  refine splitGap ?_ step435068 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435069⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435070⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361868 : Forces 13 101 14 [1,6,0,4,9,11,10,8,0,12,2,3] [] Required := by
  refine advance 9 11 ?_ step410512
  decide +kernel

theorem step276762 : Forces 13 101 13 [1,6,0,4,9,11,10,8,0,12,2,3] [] Required := by
  refine advance 3 5 ?_ step361868
  decide +kernel

theorem step189215 : Forces 13 101 12 [1,6,0,4,9,11,10,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step276759 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276760⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276761⟩, step276762⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276763 : Forces 13 101 13 [1,6,0,4,9,0,10,8,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step276764 : Forces 13 101 13 [1,6,12,4,9,0,10,8,11,0,2,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step410513 : Forces 13 101 15 [1,6,0,4,9,12,10,8,11,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step410514 : Forces 13 101 15 [1,6,14,4,9,12,10,8,11,0,2,3] [] Required := by
  refine collision 2 4 6 8 18 ?_
  decide +kernel

theorem step410515 : Forces 13 101 15 [1,6,0,4,9,12,10,8,11,14,2,3] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step361869 : Forces 13 101 14 [1,6,0,4,9,12,10,8,11,0,2,3] [] Required := by
  refine splitGap ?_ step410513 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410514⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410515⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276765 : Forces 13 101 13 [1,6,0,4,9,12,10,8,11,0,2,3] [] Required := by
  refine advance 3 5 ?_ step361869
  decide +kernel

theorem step435071 : Forces 13 101 16 [1,6,0,4,9,0,10,8,11,12,2,3] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step435072 : Forces 13 101 16 [1,6,15,4,9,0,10,8,11,12,2,3] [] Required := by
  refine collision 2 5 8 12 28 ?_
  decide +kernel

theorem step435073 : Forces 13 101 16 [1,6,0,4,9,15,10,8,11,12,2,3] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step410516 : Forces 13 101 15 [1,6,0,4,9,0,10,8,11,12,2,3] [] Required := by
  refine splitGap ?_ step435071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435072⟩, True.intro⟩, True.intro⟩, step435073⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361870 : Forces 13 101 14 [1,6,0,4,9,0,10,8,11,12,2,3] [] Required := by
  refine advance 9 11 ?_ step410516
  decide +kernel

theorem step276766 : Forces 13 101 13 [1,6,0,4,9,0,10,8,11,12,2,3] [] Required := by
  refine advance 3 5 ?_ step361870
  decide +kernel

theorem step189216 : Forces 13 101 12 [1,6,0,4,9,0,10,8,11,0,2,3] [] Required := by
  refine splitGap ?_ step276763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276764⟩, True.intro⟩, True.intro⟩, step276765⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276766⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189217 : Forces 13 101 12 [1,6,0,4,9,0,10,8,0,11,2,3] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step119068 : Forces 13 101 11 [1,6,0,4,9,0,10,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step189213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189214⟩, True.intro⟩, True.intro⟩, step189215⟩, True.intro⟩, True.intro⟩, step189216⟩, step189217⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189218 : Forces 13 101 12 [1,6,0,4,9,0,0,8,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step189219 : Forces 13 101 12 [1,6,11,4,9,0,0,8,10,0,2,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step276767 : Forces 13 101 13 [1,6,0,4,9,11,0,8,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step276768 : Forces 13 101 13 [1,6,12,4,9,11,0,8,10,0,2,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step276769 : Forces 13 101 13 [1,6,0,4,9,11,12,8,10,0,2,3] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step276770 : Forces 13 101 13 [1,6,0,4,9,11,0,8,10,12,2,3] [] Required := by
  refine collision 3 6 8 11 24 ?_
  decide +kernel

theorem step189220 : Forces 13 101 12 [1,6,0,4,9,11,0,8,10,0,2,3] [] Required := by
  refine splitGap ?_ step276767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276768⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276769⟩, True.intro⟩, True.intro⟩, step276770⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276771 : Forces 13 101 13 [1,6,0,4,9,0,11,8,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step276772 : Forces 13 101 13 [1,6,12,4,9,0,11,8,10,0,2,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step410517 : Forces 13 101 15 [1,6,0,4,9,12,11,8,10,0,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step410518 : Forces 13 101 15 [1,6,14,4,9,12,11,8,10,0,2,3] [] Required := by
  refine collision 2 4 7 9 18 ?_
  decide +kernel

theorem step410519 : Forces 13 101 15 [1,6,0,4,9,12,11,8,10,14,2,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step361871 : Forces 13 101 14 [1,6,0,4,9,12,11,8,10,0,2,3] [] Required := by
  refine splitGap ?_ step410517 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410518⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410519⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276773 : Forces 13 101 13 [1,6,0,4,9,12,11,8,10,0,2,3] [] Required := by
  refine advance 3 5 ?_ step361871
  decide +kernel

theorem step435074 : Forces 13 101 16 [1,6,0,4,9,0,11,8,10,12,2,3] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step435075 : Forces 13 101 16 [1,6,15,4,9,0,11,8,10,12,2,3] [] Required := by
  refine collision 0 3 8 10 22 ?_
  decide +kernel

theorem step435076 : Forces 13 101 16 [1,6,0,4,9,15,11,8,10,12,2,3] [] Required := by
  refine collision 4 6 8 11 24 ?_
  decide +kernel

theorem step410520 : Forces 13 101 15 [1,6,0,4,9,0,11,8,10,12,2,3] [] Required := by
  refine splitGap ?_ step435074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435075⟩, True.intro⟩, True.intro⟩, step435076⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361872 : Forces 13 101 14 [1,6,0,4,9,0,11,8,10,12,2,3] [] Required := by
  refine advance 9 11 ?_ step410520
  decide +kernel

theorem step276774 : Forces 13 101 13 [1,6,0,4,9,0,11,8,10,12,2,3] [] Required := by
  refine advance 3 5 ?_ step361872
  decide +kernel

theorem step189221 : Forces 13 101 12 [1,6,0,4,9,0,11,8,10,0,2,3] [] Required := by
  refine splitGap ?_ step276771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276772⟩, True.intro⟩, True.intro⟩, step276773⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276774⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189222 : Forces 13 101 12 [1,6,0,4,9,0,0,8,10,11,2,3] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step119069 : Forces 13 101 11 [1,6,0,4,9,0,0,8,10,0,2,3] [] Required := by
  refine splitGap ?_ step189218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189219⟩, True.intro⟩, True.intro⟩, step189220⟩, step189221⟩, True.intro⟩, True.intro⟩, step189222⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119070 : Forces 13 101 11 [1,6,0,4,9,0,0,8,0,10,2,3] [] Required := by
  refine priced 1 [(1,p 0x4a523c631818c6)] ?_
  decide +kernel

theorem step64640 : Forces 13 101 10 [1,6,0,4,9,0,0,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step119065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119066⟩, True.intro⟩, True.intro⟩, step119067⟩, step119068⟩, True.intro⟩, step119069⟩, step119070⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119071 : Forces 13 101 11 [1,6,0,4,0,9,0,8,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step119072 : Forces 13 101 11 [1,6,10,4,0,9,0,8,0,0,2,3] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step189223 : Forces 13 101 12 [1,6,0,4,10,9,0,8,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step189224 : Forces 13 101 12 [1,6,11,4,10,9,0,8,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step189225 : Forces 13 101 12 [1,6,0,4,10,9,11,8,0,0,2,3] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step189226 : Forces 13 101 12 [1,6,0,4,10,9,0,8,11,0,2,3] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step276775 : Forces 13 101 13 [1,6,0,4,10,9,0,8,0,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step276776 : Forces 13 101 13 [1,6,12,4,10,9,0,8,0,11,2,3] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step435077 : Forces 13 101 16 [1,6,0,4,10,9,12,8,0,11,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step435078 : Forces 13 101 16 [1,6,15,4,10,9,12,8,0,11,2,3] [] Required := by
  refine collision 2 5 5 8 29 ?_
  decide +kernel

theorem step435079 : Forces 13 101 16 [1,6,0,4,10,9,12,8,15,11,2,3] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step410521 : Forces 13 101 15 [1,6,0,4,10,9,12,8,0,11,2,3] [] Required := by
  refine splitGap ?_ step435077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435078⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435079⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361873 : Forces 13 101 14 [1,6,0,4,10,9,12,8,0,11,2,3] [] Required := by
  refine advance 3 5 ?_ step410521
  decide +kernel

theorem step276777 : Forces 13 101 13 [1,6,0,4,10,9,12,8,0,11,2,3] [] Required := by
  refine advance 9 11 ?_ step361873
  decide +kernel

theorem step276778 : Forces 13 101 13 [1,6,0,4,10,9,0,8,12,11,2,3] [] Required := by
  refine collision 3 6 8 10 23 ?_
  decide +kernel

theorem step189227 : Forces 13 101 12 [1,6,0,4,10,9,0,8,0,11,2,3] [] Required := by
  refine splitGap ?_ step276775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276776⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276777⟩, True.intro⟩, step276778⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119073 : Forces 13 101 11 [1,6,0,4,10,9,0,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step189223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189224⟩, True.intro⟩, True.intro⟩, True.intro⟩, step189225⟩, True.intro⟩, step189226⟩, step189227⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189228 : Forces 13 101 12 [1,6,0,4,0,9,10,8,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step189229 : Forces 13 101 12 [1,6,11,4,0,9,10,8,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step276779 : Forces 13 101 13 [1,6,0,4,11,9,10,8,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step276780 : Forces 13 101 13 [1,6,12,4,11,9,10,8,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step276781 : Forces 13 101 13 [1,6,0,4,11,9,10,8,12,0,2,3] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step361874 : Forces 13 101 14 [1,6,0,4,11,9,10,8,0,12,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step361875 : Forces 13 101 14 [1,6,13,4,11,9,10,8,0,12,2,3] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step361876 : Forces 13 101 14 [1,6,0,4,11,9,10,8,13,12,2,3] [] Required := by
  refine collision 4 7 8 12 30 ?_
  decide +kernel

theorem step276782 : Forces 13 101 13 [1,6,0,4,11,9,10,8,0,12,2,3] [] Required := by
  refine splitGap ?_ step361874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361875⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361876⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189230 : Forces 13 101 12 [1,6,0,4,11,9,10,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step276779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276780⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276781⟩, step276782⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189231 : Forces 13 101 12 [1,6,0,4,0,9,10,8,11,0,2,3] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step276783 : Forces 13 101 13 [1,6,0,4,0,9,10,8,0,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step276784 : Forces 13 101 13 [1,6,12,4,0,9,10,8,0,11,2,3] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step276785 : Forces 13 101 13 [1,6,0,4,12,9,10,8,0,11,2,3] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step410522 : Forces 13 101 15 [1,6,0,4,0,9,10,8,12,11,2,3] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step410523 : Forces 13 101 15 [1,6,14,4,0,9,10,8,12,11,2,3] [] Required := by
  refine collision 0 4 8 11 25 ?_
  decide +kernel

theorem step410524 : Forces 13 101 15 [1,6,0,4,14,9,10,8,12,11,2,3] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step361877 : Forces 13 101 14 [1,6,0,4,0,9,10,8,12,11,2,3] [] Required := by
  refine splitGap ?_ step410522 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410523⟩, True.intro⟩, step410524⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276786 : Forces 13 101 13 [1,6,0,4,0,9,10,8,12,11,2,3] [] Required := by
  refine advance 9 11 ?_ step361877
  decide +kernel

theorem step189232 : Forces 13 101 12 [1,6,0,4,0,9,10,8,0,11,2,3] [] Required := by
  refine splitGap ?_ step276783 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276784⟩, True.intro⟩, step276785⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276786⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119074 : Forces 13 101 11 [1,6,0,4,0,9,10,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step189228 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189229⟩, True.intro⟩, step189230⟩, True.intro⟩, True.intro⟩, True.intro⟩, step189231⟩, step189232⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189233 : Forces 13 101 12 [1,6,0,4,0,9,0,8,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step189234 : Forces 13 101 12 [1,6,11,4,0,9,0,8,10,0,2,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step276787 : Forces 13 101 13 [1,6,0,4,11,9,0,8,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step276788 : Forces 13 101 13 [1,6,12,4,11,9,0,8,10,0,2,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step276789 : Forces 13 101 13 [1,6,0,4,11,9,12,8,10,0,2,3] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step276790 : Forces 13 101 13 [1,6,0,4,11,9,0,8,10,12,2,3] [] Required := by
  refine collision 3 6 8 11 24 ?_
  decide +kernel

theorem step189235 : Forces 13 101 12 [1,6,0,4,11,9,0,8,10,0,2,3] [] Required := by
  refine splitGap ?_ step276787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276788⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276789⟩, True.intro⟩, True.intro⟩, step276790⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276791 : Forces 13 101 13 [1,6,0,4,0,9,11,8,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step276792 : Forces 13 101 13 [1,6,12,4,0,9,11,8,10,0,2,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step361878 : Forces 13 101 14 [1,6,0,4,12,9,11,8,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step361879 : Forces 13 101 14 [1,6,13,4,12,9,11,8,10,0,2,3] [] Required := by
  refine collision 2 5 6 9 29 ?_
  decide +kernel

theorem step361880 : Forces 13 101 14 [1,6,0,4,12,9,11,8,10,13,2,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step276793 : Forces 13 101 13 [1,6,0,4,12,9,11,8,10,0,2,3] [] Required := by
  refine splitGap ?_ step361878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361879⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361880⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361881 : Forces 13 101 14 [1,6,0,4,0,9,11,8,10,12,2,3] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step361882 : Forces 13 101 14 [1,6,13,4,0,9,11,8,10,12,2,3] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step361883 : Forces 13 101 14 [1,6,0,4,13,9,11,8,10,12,2,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step276794 : Forces 13 101 13 [1,6,0,4,0,9,11,8,10,12,2,3] [] Required := by
  refine splitGap ?_ step361881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361882⟩, True.intro⟩, step361883⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189236 : Forces 13 101 12 [1,6,0,4,0,9,11,8,10,0,2,3] [] Required := by
  refine splitGap ?_ step276791 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276792⟩, True.intro⟩, step276793⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276794⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189237 : Forces 13 101 12 [1,6,0,4,0,9,0,8,10,11,2,3] [] Required := by
  refine priced 10003 [(1429,p 0x1320e61e31482c418820c2),(1428,p 0x739c294a)] ?_
  decide +kernel

theorem step119075 : Forces 13 101 11 [1,6,0,4,0,9,0,8,10,0,2,3] [] Required := by
  refine splitGap ?_ step189233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189234⟩, True.intro⟩, step189235⟩, True.intro⟩, step189236⟩, True.intro⟩, True.intro⟩, step189237⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189238 : Forces 13 101 12 [1,6,0,4,0,9,0,8,0,10,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step189239 : Forces 13 101 12 [1,6,11,4,0,9,0,8,0,10,2,3] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step189240 : Forces 13 101 12 [1,6,0,4,11,9,0,8,0,10,2,3] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step361884 : Forces 13 101 14 [1,6,0,4,0,9,11,8,0,10,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step361885 : Forces 13 101 14 [1,6,13,4,0,9,11,8,0,10,2,3] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step410525 : Forces 13 101 15 [1,6,0,4,13,9,11,8,0,10,2,3] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step410526 : Forces 13 101 15 [1,6,14,4,13,9,11,8,0,10,2,3] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step410527 : Forces 13 101 15 [1,6,0,4,13,9,11,8,14,10,2,3] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step361886 : Forces 13 101 14 [1,6,0,4,13,9,11,8,0,10,2,3] [] Required := by
  refine splitGap ?_ step410525 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410526⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410527⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361887 : Forces 13 101 14 [1,6,0,4,0,9,11,8,13,10,2,3] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step276795 : Forces 13 101 13 [1,6,0,4,0,9,11,8,0,10,2,3] [] Required := by
  refine splitGap ?_ step361884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361885⟩, True.intro⟩, step361886⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361887⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189241 : Forces 13 101 12 [1,6,0,4,0,9,11,8,0,10,2,3] [] Required := by
  refine advance 9 11 ?_ step276795
  decide +kernel

theorem step189242 : Forces 13 101 12 [1,6,0,4,0,9,0,8,11,10,2,3] [] Required := by
  refine priced 10003 [(1429,p 0x1320e61e31482c418820c2),(1428,p 0x739c294a)] ?_
  decide +kernel

theorem step119076 : Forces 13 101 11 [1,6,0,4,0,9,0,8,0,10,2,3] [] Required := by
  refine splitGap ?_ step189238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189239⟩, True.intro⟩, step189240⟩, True.intro⟩, step189241⟩, True.intro⟩, step189242⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64641 : Forces 13 101 10 [1,6,0,4,0,9,0,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step119071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119072⟩, True.intro⟩, step119073⟩, True.intro⟩, step119074⟩, True.intro⟩, step119075⟩, step119076⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119077 : Forces 13 101 11 [1,6,0,4,0,0,9,8,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step119078 : Forces 13 101 11 [1,6,10,4,0,0,9,8,0,0,2,3] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step189243 : Forces 13 101 12 [1,6,0,4,10,0,9,8,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step189244 : Forces 13 101 12 [1,6,11,4,10,0,9,8,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step276796 : Forces 13 101 13 [1,6,0,4,10,11,9,8,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step276797 : Forces 13 101 13 [1,6,12,4,10,11,9,8,0,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c),(1,p 0x196494a04a4e),(1,p 0xca64a50)] ?_
  decide +kernel

theorem step276798 : Forces 13 101 13 [1,6,0,4,10,11,9,8,12,0,2,3] [] Required := by
  refine collision 5 7 7 9 20 ?_
  decide +kernel

theorem step276799 : Forces 13 101 13 [1,6,0,4,10,11,9,8,0,12,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step189245 : Forces 13 101 12 [1,6,0,4,10,11,9,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step276796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276797⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276798⟩, step276799⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276800 : Forces 13 101 13 [1,6,0,4,10,0,9,8,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step276801 : Forces 13 101 13 [1,6,12,4,10,0,9,8,11,0,2,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step361888 : Forces 13 101 14 [1,6,0,4,10,12,9,8,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step361889 : Forces 13 101 14 [1,6,13,4,10,12,9,8,11,0,2,3] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step361890 : Forces 13 101 14 [1,6,0,4,10,12,9,8,11,13,2,3] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step276802 : Forces 13 101 13 [1,6,0,4,10,12,9,8,11,0,2,3] [] Required := by
  refine splitGap ?_ step361888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361889⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361890⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276803 : Forces 13 101 13 [1,6,0,4,10,0,9,8,11,12,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step189246 : Forces 13 101 12 [1,6,0,4,10,0,9,8,11,0,2,3] [] Required := by
  refine splitGap ?_ step276800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276801⟩, True.intro⟩, True.intro⟩, step276802⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276803⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276804 : Forces 13 101 13 [1,6,0,4,10,0,9,8,0,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step276805 : Forces 13 101 13 [1,6,12,4,10,0,9,8,0,11,2,3] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step435080 : Forces 13 101 16 [1,6,0,4,10,12,9,8,0,11,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step435081 : Forces 13 101 16 [1,6,15,4,10,12,9,8,0,11,2,3] [] Required := by
  refine collision 2 5 5 8 29 ?_
  decide +kernel

theorem step435082 : Forces 13 101 16 [1,6,0,4,10,12,9,8,15,11,2,3] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step410528 : Forces 13 101 15 [1,6,0,4,10,12,9,8,0,11,2,3] [] Required := by
  refine splitGap ?_ step435080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435081⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step435082⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361891 : Forces 13 101 14 [1,6,0,4,10,12,9,8,0,11,2,3] [] Required := by
  refine advance 3 5 ?_ step410528
  decide +kernel

theorem step276806 : Forces 13 101 13 [1,6,0,4,10,12,9,8,0,11,2,3] [] Required := by
  refine advance 9 11 ?_ step361891
  decide +kernel

theorem step435083 : Forces 13 101 16 [1,6,0,4,10,0,9,8,12,11,2,3] [15] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step435084 : Forces 13 101 16 [1,6,15,4,10,0,9,8,12,11,2,3] [] Required := by
  refine collision 1 4 8 11 25 ?_
  decide +kernel

theorem step435085 : Forces 13 101 16 [1,6,0,4,10,15,9,8,12,11,2,3] [] Required := by
  refine collision 4 6 8 11 25 ?_
  decide +kernel

theorem step410529 : Forces 13 101 15 [1,6,0,4,10,0,9,8,12,11,2,3] [] Required := by
  refine splitGap ?_ step435083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step435084⟩, True.intro⟩, True.intro⟩, step435085⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361892 : Forces 13 101 14 [1,6,0,4,10,0,9,8,12,11,2,3] [] Required := by
  refine advance 3 5 ?_ step410529
  decide +kernel

theorem step276807 : Forces 13 101 13 [1,6,0,4,10,0,9,8,12,11,2,3] [] Required := by
  refine advance 9 11 ?_ step361892
  decide +kernel

theorem step189247 : Forces 13 101 12 [1,6,0,4,10,0,9,8,0,11,2,3] [] Required := by
  refine splitGap ?_ step276804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276805⟩, True.intro⟩, True.intro⟩, step276806⟩, True.intro⟩, True.intro⟩, step276807⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119079 : Forces 13 101 11 [1,6,0,4,10,0,9,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step189243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189244⟩, True.intro⟩, True.intro⟩, step189245⟩, True.intro⟩, True.intro⟩, step189246⟩, step189247⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189248 : Forces 13 101 12 [1,6,0,4,0,10,9,8,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step189249 : Forces 13 101 12 [1,6,11,4,0,10,9,8,0,0,2,3] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step276808 : Forces 13 101 13 [1,6,0,4,11,10,9,8,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step276809 : Forces 13 101 13 [1,6,12,4,11,10,9,8,0,0,2,3] [] Required := by
  refine collision 2 5 5 8 27 ?_
  decide +kernel

theorem step361893 : Forces 13 101 14 [1,6,0,4,11,10,9,8,12,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step361894 : Forces 13 101 14 [1,6,13,4,11,10,9,8,12,0,2,3] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step361895 : Forces 13 101 14 [1,6,0,4,11,10,9,8,12,13,2,3] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step276810 : Forces 13 101 13 [1,6,0,4,11,10,9,8,12,0,2,3] [] Required := by
  refine splitGap ?_ step361893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361894⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361895⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276811 : Forces 13 101 13 [1,6,0,4,11,10,9,8,0,12,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step189250 : Forces 13 101 12 [1,6,0,4,11,10,9,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step276808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276809⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276810⟩, step276811⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189251 : Forces 13 101 12 [1,6,0,4,0,10,9,8,11,0,2,3] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step276812 : Forces 13 101 13 [1,6,0,4,0,10,9,8,0,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step276813 : Forces 13 101 13 [1,6,12,4,0,10,9,8,0,11,2,3] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step276814 : Forces 13 101 13 [1,6,0,4,12,10,9,8,0,11,2,3] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step410530 : Forces 13 101 15 [1,6,0,4,0,10,9,8,12,11,2,3] [14] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step410531 : Forces 13 101 15 [1,6,14,4,0,10,9,8,12,11,2,3] [] Required := by
  refine collision 0 4 8 11 25 ?_
  decide +kernel

theorem step410532 : Forces 13 101 15 [1,6,0,4,14,10,9,8,12,11,2,3] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step361896 : Forces 13 101 14 [1,6,0,4,0,10,9,8,12,11,2,3] [] Required := by
  refine splitGap ?_ step410530 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410531⟩, True.intro⟩, step410532⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276815 : Forces 13 101 13 [1,6,0,4,0,10,9,8,12,11,2,3] [] Required := by
  refine advance 9 11 ?_ step361896
  decide +kernel

theorem step189252 : Forces 13 101 12 [1,6,0,4,0,10,9,8,0,11,2,3] [] Required := by
  refine splitGap ?_ step276812 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276813⟩, True.intro⟩, step276814⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276815⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119080 : Forces 13 101 11 [1,6,0,4,0,10,9,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step189248 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189249⟩, True.intro⟩, step189250⟩, True.intro⟩, True.intro⟩, True.intro⟩, step189251⟩, step189252⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189253 : Forces 13 101 12 [1,6,0,4,0,0,9,8,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step189254 : Forces 13 101 12 [1,6,11,4,0,0,9,8,10,0,2,3] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step276816 : Forces 13 101 13 [1,6,0,4,11,0,9,8,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step276817 : Forces 13 101 13 [1,6,12,4,11,0,9,8,10,0,2,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step276818 : Forces 13 101 13 [1,6,0,4,11,12,9,8,10,0,2,3] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step276819 : Forces 13 101 13 [1,6,0,4,11,0,9,8,10,12,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step189255 : Forces 13 101 12 [1,6,0,4,11,0,9,8,10,0,2,3] [] Required := by
  refine splitGap ?_ step276816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276817⟩, True.intro⟩, True.intro⟩, step276818⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276819⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276820 : Forces 13 101 13 [1,6,0,4,0,11,9,8,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step276821 : Forces 13 101 13 [1,6,12,4,0,11,9,8,10,0,2,3] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step276822 : Forces 13 101 13 [1,6,0,4,12,11,9,8,10,0,2,3] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step276823 : Forces 13 101 13 [1,6,0,4,0,11,9,8,10,12,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step189256 : Forces 13 101 12 [1,6,0,4,0,11,9,8,10,0,2,3] [] Required := by
  refine splitGap ?_ step276820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276821⟩, True.intro⟩, step276822⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276823⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189257 : Forces 13 101 12 [1,6,0,4,0,0,9,8,10,11,2,3] [] Required := by
  refine priced 10000 [(667,p 0x9a239482c518828c2),(666,p 0x89e314824418820c2)] ?_
  decide +kernel

theorem step119081 : Forces 13 101 11 [1,6,0,4,0,0,9,8,10,0,2,3] [] Required := by
  refine splitGap ?_ step189253 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189254⟩, True.intro⟩, step189255⟩, step189256⟩, True.intro⟩, True.intro⟩, True.intro⟩, step189257⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189258 : Forces 13 101 12 [1,6,0,4,0,0,9,8,0,10,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step189259 : Forces 13 101 12 [1,6,11,4,0,0,9,8,0,10,2,3] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step189260 : Forces 13 101 12 [1,6,0,4,11,0,9,8,0,10,2,3] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step361897 : Forces 13 101 14 [1,6,0,4,0,11,9,8,0,10,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step361898 : Forces 13 101 14 [1,6,13,4,0,11,9,8,0,10,2,3] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step361899 : Forces 13 101 14 [1,6,0,4,13,11,9,8,0,10,2,3] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step361900 : Forces 13 101 14 [1,6,0,4,0,11,9,8,13,10,2,3] [] Required := by
  refine collision 5 8 8 12 28 ?_
  decide +kernel

theorem step276824 : Forces 13 101 13 [1,6,0,4,0,11,9,8,0,10,2,3] [] Required := by
  refine splitGap ?_ step361897 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361898⟩, True.intro⟩, step361899⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361900⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189261 : Forces 13 101 12 [1,6,0,4,0,11,9,8,0,10,2,3] [] Required := by
  refine advance 9 11 ?_ step276824
  decide +kernel

theorem step189262 : Forces 13 101 12 [1,6,0,4,0,0,9,8,11,10,2,3] [] Required := by
  refine priced 10000 [(667,p 0x9a239482c518828c2),(666,p 0x89e314824418820c2)] ?_
  decide +kernel

theorem step119082 : Forces 13 101 11 [1,6,0,4,0,0,9,8,0,10,2,3] [] Required := by
  refine splitGap ?_ step189258 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189259⟩, True.intro⟩, step189260⟩, step189261⟩, True.intro⟩, True.intro⟩, step189262⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64642 : Forces 13 101 10 [1,6,0,4,0,0,9,8,0,0,2,3] [] Required := by
  refine splitGap ?_ step119077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119078⟩, True.intro⟩, step119079⟩, step119080⟩, True.intro⟩, True.intro⟩, step119081⟩, step119082⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119083 : Forces 13 101 11 [1,6,0,4,0,0,0,8,9,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step119084 : Forces 13 101 11 [1,6,10,4,0,0,0,8,9,0,2,3] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step189263 : Forces 13 101 12 [1,6,0,4,10,0,0,8,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step189264 : Forces 13 101 12 [1,6,11,4,10,0,0,8,9,0,2,3] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step276825 : Forces 13 101 13 [1,6,0,4,10,11,0,8,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step276826 : Forces 13 101 13 [1,6,12,4,10,11,0,8,9,0,2,3] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step361901 : Forces 13 101 14 [1,6,0,4,10,11,12,8,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step361902 : Forces 13 101 14 [1,6,13,4,10,11,12,8,9,0,2,3] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step445543 : Forces 13 101 17 [1,6,0,4,10,11,12,8,9,13,2,3] [16] Required := by
  refine priced 18 [(1,p 0x2c518828c2),(1,p 0x24418820c2),(1,p 0x1c318818c2)] ?_
  decide +kernel

theorem step445544 : Forces 13 101 17 [1,6,16,4,10,11,12,8,9,13,2,3] [] Required := by
  refine collision 0 4 8 12 27 ?_
  decide +kernel

theorem step435086 : Forces 13 101 16 [1,6,0,4,10,11,12,8,9,13,2,3] [] Required := by
  refine splitGap ?_ step445543 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445544⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410533 : Forces 13 101 15 [1,6,0,4,10,11,12,8,9,13,2,3] [] Required := by
  refine advance 9 11 ?_ step435086
  decide +kernel

theorem step361903 : Forces 13 101 14 [1,6,0,4,10,11,12,8,9,13,2,3] [] Required := by
  refine advance 3 5 ?_ step410533
  decide +kernel

theorem step276827 : Forces 13 101 13 [1,6,0,4,10,11,12,8,9,0,2,3] [] Required := by
  refine splitGap ?_ step361901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361902⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361903⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276828 : Forces 13 101 13 [1,6,0,4,10,11,0,8,9,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step189265 : Forces 13 101 12 [1,6,0,4,10,11,0,8,9,0,2,3] [] Required := by
  refine splitGap ?_ step276825 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276826⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276827⟩, True.intro⟩, True.intro⟩, step276828⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276829 : Forces 13 101 13 [1,6,0,4,10,0,11,8,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step276830 : Forces 13 101 13 [1,6,12,4,10,0,11,8,9,0,2,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step361904 : Forces 13 101 14 [1,6,0,4,10,12,11,8,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step361905 : Forces 13 101 14 [1,6,13,4,10,12,11,8,9,0,2,3] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step361906 : Forces 13 101 14 [1,6,0,4,10,12,11,8,9,13,2,3] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step276831 : Forces 13 101 13 [1,6,0,4,10,12,11,8,9,0,2,3] [] Required := by
  refine splitGap ?_ step361904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361905⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361906⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276832 : Forces 13 101 13 [1,6,0,4,10,0,11,8,9,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step189266 : Forces 13 101 12 [1,6,0,4,10,0,11,8,9,0,2,3] [] Required := by
  refine splitGap ?_ step276829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276830⟩, True.intro⟩, True.intro⟩, step276831⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276832⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189267 : Forces 13 101 12 [1,6,0,4,10,0,0,8,9,11,2,3] [] Required := by
  refine priced 6 [(1,p 0x13447314318824418820c2)] ?_
  decide +kernel

theorem step119085 : Forces 13 101 11 [1,6,0,4,10,0,0,8,9,0,2,3] [] Required := by
  refine splitGap ?_ step189263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189264⟩, True.intro⟩, True.intro⟩, step189265⟩, step189266⟩, True.intro⟩, True.intro⟩, step189267⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189268 : Forces 13 101 12 [1,6,0,4,0,10,0,8,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step189269 : Forces 13 101 12 [1,6,11,4,0,10,0,8,9,0,2,3] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step276833 : Forces 13 101 13 [1,6,0,4,11,10,0,8,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step276834 : Forces 13 101 13 [1,6,12,4,11,10,0,8,9,0,2,3] [] Required := by
  refine priced 9999 [(833,p 0xc98a48c520992730839439c8),(834,p 0x314a2239cc)] ?_
  decide +kernel

theorem step361907 : Forces 13 101 14 [1,6,0,4,11,10,12,8,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step361908 : Forces 13 101 14 [1,6,13,4,11,10,12,8,9,0,2,3] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step361909 : Forces 13 101 14 [1,6,0,4,11,10,12,8,9,13,2,3] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step276835 : Forces 13 101 13 [1,6,0,4,11,10,12,8,9,0,2,3] [] Required := by
  refine splitGap ?_ step361907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361908⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361909⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276836 : Forces 13 101 13 [1,6,0,4,11,10,0,8,9,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step189270 : Forces 13 101 12 [1,6,0,4,11,10,0,8,9,0,2,3] [] Required := by
  refine splitGap ?_ step276833 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276834⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276835⟩, True.intro⟩, True.intro⟩, step276836⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276837 : Forces 13 101 13 [1,6,0,4,0,10,11,8,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step276838 : Forces 13 101 13 [1,6,12,4,0,10,11,8,9,0,2,3] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step361910 : Forces 13 101 14 [1,6,0,4,12,10,11,8,9,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step361911 : Forces 13 101 14 [1,6,13,4,12,10,11,8,9,0,2,3] [] Required := by
  refine collision 2 4 7 9 17 ?_
  decide +kernel

theorem step361912 : Forces 13 101 14 [1,6,0,4,12,10,11,8,9,13,2,3] [] Required := by
  refine collision 4 6 8 10 22 ?_
  decide +kernel

theorem step276839 : Forces 13 101 13 [1,6,0,4,12,10,11,8,9,0,2,3] [] Required := by
  refine splitGap ?_ step361910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361911⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361912⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276840 : Forces 13 101 13 [1,6,0,4,0,10,11,8,9,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step189271 : Forces 13 101 12 [1,6,0,4,0,10,11,8,9,0,2,3] [] Required := by
  refine splitGap ?_ step276837 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276838⟩, True.intro⟩, step276839⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276840⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189272 : Forces 13 101 12 [1,6,0,4,0,10,0,8,9,11,2,3] [] Required := by
  refine priced 10003 [(1429,p 0x1320e61e31482c418820c2),(1428,p 0x739c294a)] ?_
  decide +kernel

theorem step119086 : Forces 13 101 11 [1,6,0,4,0,10,0,8,9,0,2,3] [] Required := by
  refine splitGap ?_ step189268 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189269⟩, True.intro⟩, step189270⟩, True.intro⟩, step189271⟩, True.intro⟩, True.intro⟩, step189272⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189273 : Forces 13 101 12 [1,6,0,4,0,0,10,8,9,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step189274 : Forces 13 101 12 [1,6,11,4,0,0,10,8,9,0,2,3] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step276841 : Forces 13 101 13 [1,6,0,4,11,0,10,8,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step276842 : Forces 13 101 13 [1,6,12,4,11,0,10,8,9,0,2,3] [] Required := by
  refine collision 2 5 6 9 27 ?_
  decide +kernel

theorem step276843 : Forces 13 101 13 [1,6,0,4,11,12,10,8,9,0,2,3] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step276844 : Forces 13 101 13 [1,6,0,4,11,0,10,8,9,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step189275 : Forces 13 101 12 [1,6,0,4,11,0,10,8,9,0,2,3] [] Required := by
  refine splitGap ?_ step276841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276842⟩, True.intro⟩, True.intro⟩, step276843⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276844⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step276845 : Forces 13 101 13 [1,6,0,4,0,11,10,8,9,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step276846 : Forces 13 101 13 [1,6,12,4,0,11,10,8,9,0,2,3] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step276847 : Forces 13 101 13 [1,6,0,4,12,11,10,8,9,0,2,3] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step276848 : Forces 13 101 13 [1,6,0,4,0,11,10,8,9,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step189276 : Forces 13 101 12 [1,6,0,4,0,11,10,8,9,0,2,3] [] Required := by
  refine splitGap ?_ step276845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step276846⟩, True.intro⟩, step276847⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step276848⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189277 : Forces 13 101 12 [1,6,0,4,0,0,10,8,9,11,2,3] [] Required := by
  refine priced 10001 [(471,p 0x9a2414834518828c2),(117,p 0x89e39482c518820c2),(118,p 0x89e39482c418820c2),(235,p 0x89e314824418820c2),(353,p 0x89a314824418820c2)] ?_
  decide +kernel

theorem step119087 : Forces 13 101 11 [1,6,0,4,0,0,10,8,9,0,2,3] [] Required := by
  refine splitGap ?_ step189273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189274⟩, True.intro⟩, step189275⟩, step189276⟩, True.intro⟩, True.intro⟩, True.intro⟩, step189277⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119088 : Forces 13 101 11 [1,6,0,4,0,0,0,8,9,10,2,3] [] Required := by
  refine priced 6 [(1,p 0x2689e314824418820c2)] ?_
  decide +kernel

theorem step64643 : Forces 13 101 10 [1,6,0,4,0,0,0,8,9,0,2,3] [] Required := by
  refine splitGap ?_ step119083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119084⟩, True.intro⟩, step119085⟩, step119086⟩, step119087⟩, True.intro⟩, True.intro⟩, step119088⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
