import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step20281 : Forces 14 118 10 [1,6,0,4,0,0,0,0,0,8,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x1b356a36baa9a2394834518828c2),(2,p 0x1b356a2aaa689e314824418820c2),(2,p 0xd5ac9a689e314a1c318818c2)] ?_
  decide +kernel

theorem step20282 : Forces 14 118 10 [1,6,9,4,0,0,0,0,0,8,0,3,2] [] Required := by
  refine priced 9999 [(370,p 0xd9ab51b55344f1ca40c51852882942),(124,p 0xd9ab51555344f18a40a51852882942),(617,p 0x366ad45554d13462902946),(1111,p 0x316b2a9a27962948)] ?_
  decide +kernel

theorem step20283 : Forces 14 118 10 [1,6,0,4,9,0,0,0,0,8,0,3,2] [] Required := by
  refine priced 10001 [(667,p 0xd9ab51b5d54c8314398834518828c2),(333,p 0xd9ab51b553448314398834518828c2),(111,p 0xd5ac89e318c)] ?_
  decide +kernel

theorem step37618 : Forces 14 118 11 [1,6,0,4,0,9,0,0,0,8,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e622394834518828c2),(2,p 0xd9ab51555320e61e314824418820c2),(2,p 0x6ad64d3447398314a1c318818c2)] ?_
  decide +kernel

theorem step37619 : Forces 14 118 11 [1,6,10,4,0,9,0,0,0,8,0,3,2] [] Required := by
  refine priced 10000 [(370,p 0x6cd5a8daaa9273111ca40c51862883142),(371,p 0x1b356a2aaa241cc3462902946),(1111,p 0xd96b5154d11ce61a2948),(1481,p 0x9a239ce)] ?_
  decide +kernel

theorem step37620 : Forces 14 118 11 [1,6,0,4,10,9,0,0,0,8,0,3,2] [] Required := by
  refine priced 10001 [(667,p 0x6cd5a8daea92730839439c834518828c2),(333,p 0x6cd5a8daa990730839439c834518828c2),(167,p 0x316b2239ce)] ?_
  decide +kernel

theorem step70876 : Forces 14 118 12 [1,6,0,4,0,9,10,0,0,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250622394834518828c2),(2,p 0x6cd5a8aaa4a0e21061e314824418820c2),(2,p 0x1ab5934c841c314a1c318818c2)] ?_
  decide +kernel

theorem step70877 : Forces 14 118 12 [1,6,11,4,0,9,10,0,0,8,0,3,2] [] Required := by
  refine priced 9996 [(370,p 0x366ad46d529071483111ca40c51852882942),(371,p 0xd9ab51554941c420c3c62902946),(370,p 0x6cd5a8aaa4a0e21061e3148),(370,p 0x6cd5a8aaa420e21061e3148)] ?_
  decide +kernel

theorem step70878 : Forces 14 118 12 [1,6,0,4,11,9,10,0,0,8,0,3,2] [] Required := by
  refine priced 10000 [(885,p 0x366ad46d52907128308414420834518828c2),(88,p 0xd9ab51954941c420c2c418820c2),(89,p 0xd9ab5154c841c420c24418820c2),(265,p 0x356b264210)] ?_
  decide +kernel

theorem step117572 : Forces 14 118 13 [1,6,0,4,0,9,10,11,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step117573 : Forces 14 118 13 [1,6,12,4,0,9,10,11,0,8,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step117574 : Forces 14 118 13 [1,6,0,4,12,9,10,11,0,8,0,3,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step152448 : Forces 14 118 14 [1,6,0,4,0,9,10,11,12,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step152449 : Forces 14 118 14 [1,6,13,4,0,9,10,11,12,8,0,3,2] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step152450 : Forces 14 118 14 [1,6,0,4,13,9,10,11,12,8,0,3,2] [] Required := by
  refine priced 9999 [(833,p 0x6cd5a86ad234518828c2),(278,p 0x6cd5a86ad224418820c2)] ?_
  decide +kernel

theorem step152451 : Forces 14 118 14 [1,6,0,4,0,9,10,11,12,8,13,3,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step117575 : Forces 14 118 13 [1,6,0,4,0,9,10,11,12,8,0,3,2] [] Required := by
  refine splitGap ?_ step152448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152449⟩, True.intro⟩, step152450⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152451⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117576 : Forces 14 118 13 [1,6,0,4,0,9,10,11,0,8,12,3,2] [] Required := by
  refine priced 13 [(1,p 0x36525025271e39482c418820c2),(1,p 0x2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step70879 : Forces 14 118 12 [1,6,0,4,0,9,10,11,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step117572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117573⟩, True.intro⟩, step117574⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117575⟩, True.intro⟩, step117576⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70880 : Forces 14 118 12 [1,6,0,4,0,9,10,0,11,8,0,3,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step70881 : Forces 14 118 12 [1,6,0,4,0,9,10,0,0,8,11,3,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step37621 : Forces 14 118 11 [1,6,0,4,0,9,10,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step70876 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70877⟩, True.intro⟩, step70878⟩, True.intro⟩, True.intro⟩, step70879⟩, step70880⟩, True.intro⟩, step70881⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70882 : Forces 14 118 12 [1,6,0,4,0,9,0,10,0,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e622394834518828c2),(2,p 0x6cd5a8a94941320e61e314824418820c2),(2,p 0x356b264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step70883 : Forces 14 118 12 [1,6,11,4,0,9,0,10,0,8,0,3,2] [] Required := by
  refine priced 10000 [(1333,p 0xd9ab51529282241cc3462902946),(667,p 0x1ab59525282241cc3462902946)] ?_
  decide +kernel

theorem step70884 : Forces 14 118 12 [1,6,0,4,11,9,0,10,0,8,0,3,2] [] Required := by
  refine priced 10003 [(667,p 0x366ad46cd4a0a92730839441c834618830c2),(333,p 0x1b356a2a525044839839ca24418820c2)] ?_
  decide +kernel

theorem step117577 : Forces 14 118 13 [1,6,0,4,0,9,11,10,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step117578 : Forces 14 118 13 [1,6,12,4,0,9,11,10,0,8,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a04a4e3c62902946)] ?_
  decide +kernel

theorem step117579 : Forces 14 118 13 [1,6,0,4,12,9,11,10,0,8,0,3,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step117580 : Forces 14 118 13 [1,6,0,4,0,9,11,10,12,8,0,3,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step117581 : Forces 14 118 13 [1,6,0,4,0,9,11,10,0,8,12,3,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step70885 : Forces 14 118 12 [1,6,0,4,0,9,11,10,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step117577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117578⟩, True.intro⟩, step117579⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117580⟩, True.intro⟩, step117581⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117582 : Forces 14 118 13 [1,6,0,4,0,9,0,10,11,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step117583 : Forces 14 118 13 [1,6,12,4,0,9,0,10,11,8,0,3,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step117584 : Forces 14 118 13 [1,6,0,4,12,9,0,10,11,8,0,3,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step117585 : Forces 14 118 13 [1,6,0,4,0,9,12,10,11,8,0,3,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step117586 : Forces 14 118 13 [1,6,0,4,0,9,0,10,11,8,12,3,2] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step70886 : Forces 14 118 12 [1,6,0,4,0,9,0,10,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step117582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117583⟩, True.intro⟩, step117584⟩, True.intro⟩, step117585⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117586⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70887 : Forces 14 118 12 [1,6,0,4,0,9,0,10,0,8,11,3,2] [] Required := by
  refine priced 16 [(1,p 0xd9a941524e622414834518828c2),(1,p 0xa92941120e61a314824418820c2)] ?_
  decide +kernel

theorem step37622 : Forces 14 118 11 [1,6,0,4,0,9,0,10,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step70882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70883⟩, True.intro⟩, step70884⟩, True.intro⟩, step70885⟩, True.intro⟩, step70886⟩, True.intro⟩, step70887⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37623 : Forces 14 118 11 [1,6,0,4,0,9,0,0,10,8,0,3,2] [] Required := by
  refine priced 10000 [(741,p 0x6cd5a86ad255524e61e394834518828c2),(370,p 0x6cd5a86ad255524e61e39482c418820c2)] ?_
  decide +kernel

theorem step37624 : Forces 14 118 11 [1,6,0,4,0,9,0,0,0,8,10,3,2] [] Required := by
  refine priced 10003 [(1071,p 0x1b55320e61e39482c418820c2),(358,p 0x174d120e61e39482c418820c2)] ?_
  decide +kernel

theorem step20284 : Forces 14 118 10 [1,6,0,4,0,9,0,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step37618 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37619⟩, True.intro⟩, step37620⟩, True.intro⟩, step37621⟩, step37622⟩, step37623⟩, True.intro⟩, step37624⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37625 : Forces 14 118 11 [1,6,0,4,0,0,9,0,0,8,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c9a2394834518828c2),(2,p 0xd9ab51554941c89e314824418820c2),(2,p 0x6ad64d321071e314a1c318818c2)] ?_
  decide +kernel

theorem step37626 : Forces 14 118 11 [1,6,10,4,0,0,9,0,0,8,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x6cd5a8baa520e44f18a40a51852882942),(1,p 0xd9ab51554941c89e3148)] ?_
  decide +kernel

theorem step37627 : Forces 14 118 11 [1,6,0,4,10,0,9,0,0,8,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x6cd5a8dae520e4c8314418834518828c2),(1,p 0x6cd5a8daa520e448314398834518828c2)] ?_
  decide +kernel

theorem step70888 : Forces 14 118 12 [1,6,0,4,0,10,9,0,0,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250622394834518828c2),(2,p 0x6cd5a8aaa4a0e21061e314824418820c2),(2,p 0x1ab5934c841c314a1c318818c2)] ?_
  decide +kernel

theorem step70889 : Forces 14 118 12 [1,6,11,4,0,10,9,0,0,8,0,3,2] [] Required := by
  refine priced 9996 [(370,p 0x366ad46d529071483111ca40c51852882942),(371,p 0xd9ab51554941c420c3c62902946),(370,p 0x6cd5a8aaa4a0e21061e3148),(370,p 0x6cd5a8aaa420e21061e3148)] ?_
  decide +kernel

theorem step70890 : Forces 14 118 12 [1,6,0,4,11,10,9,0,0,8,0,3,2] [] Required := by
  refine priced 10000 [(885,p 0x366ad46d52907128308414420834518828c2),(88,p 0xd9ab51954941c420c2c418820c2),(89,p 0xd9ab5154c841c420c24418820c2),(265,p 0x356b264210)] ?_
  decide +kernel

theorem step117587 : Forces 14 118 13 [1,6,0,4,0,10,9,11,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step117588 : Forces 14 118 13 [1,6,12,4,0,10,9,11,0,8,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step117589 : Forces 14 118 13 [1,6,0,4,12,10,9,11,0,8,0,3,2] [] Required := by
  refine priced 10001 [(741,p 0x6cd5a8d96940a49c4a4c34518828c2),(370,p 0x366ad454a4a04a4e2c418820c2)] ?_
  decide +kernel

theorem step117590 : Forces 14 118 13 [1,6,0,4,0,10,9,11,12,8,0,3,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step117591 : Forces 14 118 13 [1,6,0,4,0,10,9,11,0,8,12,3,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step70891 : Forces 14 118 12 [1,6,0,4,0,10,9,11,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step117587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117588⟩, True.intro⟩, step117589⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117590⟩, True.intro⟩, step117591⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70892 : Forces 14 118 12 [1,6,0,4,0,10,9,0,11,8,0,3,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step70893 : Forces 14 118 12 [1,6,0,4,0,10,9,0,0,8,11,3,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step37628 : Forces 14 118 11 [1,6,0,4,0,10,9,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step70888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70889⟩, True.intro⟩, step70890⟩, True.intro⟩, True.intro⟩, step70891⟩, step70892⟩, True.intro⟩, step70893⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70894 : Forces 14 118 12 [1,6,0,4,0,0,9,10,0,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a2394834518828c2),(2,p 0x6cd5a8a94940949c89e314824418820c2),(2,p 0x1ab59325281e314a1c318818c2)] ?_
  decide +kernel

theorem step70895 : Forces 14 118 12 [1,6,11,4,0,0,9,10,0,8,0,3,2] [] Required := by
  refine priced 20 [(2,p 0x366ad45ca4a0524e44f18a40a51852882942),(1,p 0xd9ab51529281293913452902946)] ?_
  decide +kernel

theorem step70896 : Forces 14 118 12 [1,6,0,4,11,0,9,10,0,8,0,3,2] [] Required := by
  refine priced 10002 [(385,p 0x366ad46cb4a0524e4c8314418834518828c2),(384,p 0x366ad46ca4a0524e44831439882c518828c2),(385,p 0x366ad45ca4a04a4e44731439882c418820c2)] ?_
  decide +kernel

theorem step117592 : Forces 14 118 13 [1,6,0,4,0,11,9,10,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step117593 : Forces 14 118 13 [1,6,12,4,0,11,9,10,0,8,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step117594 : Forces 14 118 13 [1,6,0,4,12,11,9,10,0,8,0,3,2] [] Required := by
  refine priced 10001 [(741,p 0x6cd5a8d96940a49c4a4c34518828c2),(370,p 0x366ad454a4a04a4e2c418820c2)] ?_
  decide +kernel

theorem step117595 : Forces 14 118 13 [1,6,0,4,0,11,9,10,12,8,0,3,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step117596 : Forces 14 118 13 [1,6,0,4,0,11,9,10,0,8,12,3,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step70897 : Forces 14 118 12 [1,6,0,4,0,11,9,10,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step117592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117593⟩, True.intro⟩, step117594⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117595⟩, True.intro⟩, step117596⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70898 : Forces 14 118 12 [1,6,0,4,0,0,9,10,11,8,0,3,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step70899 : Forces 14 118 12 [1,6,0,4,0,0,9,10,0,8,11,3,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step37629 : Forces 14 118 11 [1,6,0,4,0,0,9,10,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step70894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70895⟩, True.intro⟩, step70896⟩, step70897⟩, True.intro⟩, True.intro⟩, step70898⟩, True.intro⟩, step70899⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37630 : Forces 14 118 11 [1,6,0,4,0,0,9,0,10,8,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad254a41c99e39482c518828c2)] ?_
  decide +kernel

theorem step37631 : Forces 14 118 11 [1,6,0,4,0,0,9,0,0,8,10,3,2] [] Required := by
  refine priced 10000 [(1042,p 0x1b54941c89e39482c418820c2),(208,p 0x1554941c89e31482c418820c2),(208,p 0x154c841c79a314824418820c2),(625,p 0x21081a294a)] ?_
  decide +kernel

theorem step20285 : Forces 14 118 10 [1,6,0,4,0,0,9,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step37625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37626⟩, True.intro⟩, step37627⟩, step37628⟩, True.intro⟩, step37629⟩, step37630⟩, True.intro⟩, step37631⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37632 : Forces 14 118 11 [1,6,0,4,0,0,0,9,0,8,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a9a2394834518828c2),(2,p 0xd9ab51529282689e314824418820c2),(2,p 0x6ad64c94a089e314a1c318818c2)] ?_
  decide +kernel

theorem step37633 : Forces 14 118 11 [1,6,10,4,0,0,0,9,0,8,0,3,2] [] Required := by
  refine priced 10001 [(357,p 0x1b356a2a52504d13c62902946),(357,p 0x1b356a2a52504d13462902946),(1072,p 0x1b2d6a2a52504d13462902946),(357,p 0xd96b5152528226962948)] ?_
  decide +kernel

theorem step37634 : Forces 14 118 11 [1,6,0,4,10,0,0,9,0,8,0,3,2] [] Required := by
  refine priced 10003 [(526,p 0x6cd5a8d9694154c8314418834518828c2),(527,p 0x6cd5a8d94941344831439882c518828c2)] ?_
  decide +kernel

theorem step70900 : Forces 14 118 12 [1,6,0,4,0,10,0,9,0,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e622394834518828c2),(2,p 0x6cd5a8a94941320e61e314824418820c2),(2,p 0x356b264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step70901 : Forces 14 118 12 [1,6,11,4,0,10,0,9,0,8,0,3,2] [] Required := by
  refine priced 10000 [(1333,p 0xd9ab51529282241cc3462902946),(667,p 0x1ab59525282241cc3462902946)] ?_
  decide +kernel

theorem step70902 : Forces 14 118 12 [1,6,0,4,11,10,0,9,0,8,0,3,2] [] Required := by
  refine priced 10003 [(667,p 0x366ad46cd4a0a92730839441c834618830c2),(333,p 0x1b356a2a525044839839ca24418820c2)] ?_
  decide +kernel

theorem step117597 : Forces 14 118 13 [1,6,0,4,0,10,11,9,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step117598 : Forces 14 118 13 [1,6,12,4,0,10,11,9,0,8,0,3,2] [] Required := by
  refine priced 25 [(1,p 0x1b356a2e5250292712930f1ca40c51852882942),(3,p 0x366ad454a4a04a4e3462902946)] ?_
  decide +kernel

theorem step117599 : Forces 14 118 13 [1,6,0,4,12,10,11,9,0,8,0,3,2] [] Required := by
  refine priced 10001 [(741,p 0x6cd5a8d96940a49c4a4c34518828c2),(370,p 0x366ad454a4a04a4e2c418820c2)] ?_
  decide +kernel

theorem step117600 : Forces 14 118 13 [1,6,0,4,0,10,11,9,12,8,0,3,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step117601 : Forces 14 118 13 [1,6,0,4,0,10,11,9,0,8,12,3,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step70903 : Forces 14 118 12 [1,6,0,4,0,10,11,9,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step117597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117598⟩, True.intro⟩, step117599⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117600⟩, True.intro⟩, step117601⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117602 : Forces 14 118 13 [1,6,0,4,0,10,0,9,11,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad4356916b41524e622394834518828c2),(2,p 0xd9ab51320e61e314824418820c2),(2,p 0x6ad6447398314a1c318818c2)] ?_
  decide +kernel

theorem step117603 : Forces 14 118 13 [1,6,12,4,0,10,0,9,11,8,0,3,2] [] Required := by
  refine collision 0 3 8 10 19 ?_
  decide +kernel

theorem step117604 : Forces 14 118 13 [1,6,0,4,12,10,0,9,11,8,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x1b356a1ab48b5a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step152452 : Forces 14 118 14 [1,6,0,4,0,10,12,9,11,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad22d6822394834518828c2),(2,p 0x1b356a1e314824418820c2),(2,p 0xd5ac314a1c318818c2)] ?_
  decide +kernel

theorem step152453 : Forces 14 118 14 [1,6,13,4,0,10,12,9,11,8,0,3,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step152454 : Forces 14 118 14 [1,6,0,4,13,10,12,9,11,8,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad034518828c2)] ?_
  decide +kernel

theorem step152455 : Forces 14 118 14 [1,6,0,4,0,10,12,9,11,8,13,3,2] [] Required := by
  refine collision 6 8 9 11 21 ?_
  decide +kernel

theorem step117605 : Forces 14 118 13 [1,6,0,4,0,10,12,9,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step152452 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step152453⟩, True.intro⟩, step152454⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step152455⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117606 : Forces 14 118 13 [1,6,0,4,0,10,0,9,11,8,12,3,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step70904 : Forces 14 118 12 [1,6,0,4,0,10,0,9,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step117602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117603⟩, True.intro⟩, step117604⟩, True.intro⟩, step117605⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117606⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70905 : Forces 14 118 12 [1,6,0,4,0,10,0,9,0,8,11,3,2] [] Required := by
  refine priced 16 [(1,p 0xd9a941524e622414834518828c2),(1,p 0xa92941120e61a314824418820c2)] ?_
  decide +kernel

theorem step37635 : Forces 14 118 11 [1,6,0,4,0,10,0,9,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step70900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70901⟩, True.intro⟩, step70902⟩, True.intro⟩, step70903⟩, True.intro⟩, step70904⟩, True.intro⟩, step70905⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70906 : Forces 14 118 12 [1,6,0,4,0,0,10,9,0,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a2394834518828c2),(2,p 0x6cd5a8a94940949c89e314824418820c2),(2,p 0x1ab59325281e314a1c318818c2)] ?_
  decide +kernel

theorem step70907 : Forces 14 118 12 [1,6,11,4,0,0,10,9,0,8,0,3,2] [] Required := by
  refine priced 20 [(2,p 0x366ad45ca4a0524e44f18a40a51852882942),(1,p 0xd9ab51529281293913452902946)] ?_
  decide +kernel

theorem step70908 : Forces 14 118 12 [1,6,0,4,11,0,10,9,0,8,0,3,2] [] Required := by
  refine priced 10002 [(385,p 0x366ad46cb4a0524e4c8314418834518828c2),(384,p 0x366ad46ca4a0524e44831439882c518828c2),(385,p 0x366ad45ca4a04a4e44731439882c418820c2)] ?_
  decide +kernel

theorem step117607 : Forces 14 118 13 [1,6,0,4,0,11,10,9,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step117608 : Forces 14 118 13 [1,6,12,4,0,11,10,9,0,8,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step117609 : Forces 14 118 13 [1,6,0,4,12,11,10,9,0,8,0,3,2] [] Required := by
  refine priced 10001 [(741,p 0x6cd5a8d96940a49c4a4c34518828c2),(370,p 0x366ad454a4a04a4e2c418820c2)] ?_
  decide +kernel

theorem step117610 : Forces 14 118 13 [1,6,0,4,0,11,10,9,12,8,0,3,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step117611 : Forces 14 118 13 [1,6,0,4,0,11,10,9,0,8,12,3,2] [] Required := by
  refine priced 7 [(1,p 0x32525025271e39482c418820c2)] ?_
  decide +kernel

theorem step70909 : Forces 14 118 12 [1,6,0,4,0,11,10,9,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step117607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117608⟩, True.intro⟩, step117609⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117610⟩, True.intro⟩, step117611⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step70910 : Forces 14 118 12 [1,6,0,4,0,0,10,9,11,8,0,3,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step70911 : Forces 14 118 12 [1,6,0,4,0,0,10,9,0,8,11,3,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step37636 : Forces 14 118 11 [1,6,0,4,0,0,10,9,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step70906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70907⟩, True.intro⟩, step70908⟩, step70909⟩, True.intro⟩, True.intro⟩, step70910⟩, True.intro⟩, step70911⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step37637 : Forces 14 118 11 [1,6,0,4,0,0,0,9,10,8,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a99e39482c518828c2)] ?_
  decide +kernel

theorem step37638 : Forces 14 118 11 [1,6,0,4,0,0,0,9,0,8,10,3,2] [] Required := by
  refine priced 10000 [(526,p 0x1b35282a9a2414834518828c2),(790,p 0x1529282289a314824418820c2),(263,p 0x79a294a),(263,p 0x739c294a)] ?_
  decide +kernel

theorem step20286 : Forces 14 118 10 [1,6,0,4,0,0,0,9,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step37632 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step37633⟩, True.intro⟩, step37634⟩, step37635⟩, step37636⟩, True.intro⟩, step37637⟩, True.intro⟩, step37638⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20287 : Forces 14 118 10 [1,6,0,4,0,0,0,0,9,8,0,3,2] [] Required := by
  refine priced 10002 [(263,p 0xd9ab50d5a4daaaa2394834518828c2),(658,p 0xd9ab50d5a4aaa99e394834518828c2),(132,p 0xd9ab50b5a4aa689a314824418820c2),(526,p 0x89e318c)] ?_
  decide +kernel

theorem step20288 : Forces 14 118 10 [1,6,0,4,0,0,0,0,0,8,9,3,2] [] Required := by
  refine priced 10003 [(952,p 0x36aa689e39482c418820c2),(477,p 0x2eaa289e31482c418820c2),(476,p 0x2279a294a)] ?_
  decide +kernel

theorem step10766 : Forces 14 118 9 [1,6,0,4,0,0,0,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step20281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20282⟩, True.intro⟩, step20283⟩, step20284⟩, step20285⟩, step20286⟩, step20287⟩, True.intro⟩, step20288⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10767 : Forces 14 118 9 [1,6,0,4,0,0,0,0,0,0,8,3,2] [] Required := by
  refine priced 10003 [(1429,p 0xdae9a689a31482c418820c2),(1428,p 0x2a9a279a294a),(1429,p 0x9a279a294a)] ?_
  decide +kernel

theorem step2046 : Forces 14 118 7 [1,0,6,4,0,0,0,0,0,0,0,3,2] [] Required := by
  refine priced 10001 [(481,p 0x36db6baa9a2394818a3162882),(288,p 0x36daaaa689e314814a3122082),(385,p 0x1b6d555344f18a4122082),(288,p 0x1b5554d13cd14a4122082),(96,p 0x6d54d344f18a50e1882)] ?_
  decide +kernel

theorem step2047 : Forces 14 118 7 [1,0,0,4,6,0,0,0,0,0,0,3,2] [] Required := by
  refine priced 10003 [(44,p 0x36db6daa992628831079a3082),(233,p 0x36db6baa99062883106962882),(407,p 0x36db6baa99062873106962882),(73,p 0x36db6aa689062873106962882),(160,p 0x36daeaa689062873105962882),(73,p 0x36daeaa688e62873105962882),(102,p 0x6d54d344631848a1082),(58,p 0x1ab59345118c60a1082),(102,p 0x1ab59344f18c60a1082)] ?_
  decide +kernel

theorem step4600 : Forces 14 118 8 [1,0,0,4,0,6,0,0,0,0,0,3,2] [7] Required := by
  refine priced 58 [(4,p 0x36db6baa49cc4472906962882),(2,p 0x36daaaa641cc3c62904922082),(2,p 0xdaa9a688e730629438e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step20289 : Forces 14 118 10 [1,7,0,4,0,6,0,0,0,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db5d524e622394834518828c2),(2,p 0x1b6d555320e61e314824418820c2),(2,p 0x6d54d3447398314a1c318818c2)] ?_
  decide +kernel

theorem step20290 : Forces 14 118 10 [1,7,9,4,0,6,0,0,0,0,0,3,2] [] Required := by
  refine priced 10002 [(526,p 0x36daeaa641cc3c62902946),(527,p 0x1b6d55511ce61a3148),(1579,p 0x195554d11ce61a2948)] ?_
  decide +kernel

theorem step20291 : Forces 14 118 10 [1,7,0,4,9,6,0,0,0,0,0,3,2] [] Required := by
  refine priced 20 [(1,p 0xdb6daea92730839441c834518828c2),(1,p 0xdb6daa992730839439c834518828c2)] ?_
  decide +kernel

theorem step20292 : Forces 14 118 10 [1,7,0,4,0,6,9,0,0,0,0,3,2] [] Required := by
  refine priced 7 [(1,p 0xdb6baa4a0e25061e39482c418820c2)] ?_
  decide +kernel

end Pure14L118
