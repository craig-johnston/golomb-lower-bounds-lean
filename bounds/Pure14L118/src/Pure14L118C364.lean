import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step30672 : Forces 14 118 11 [1,3,0,0,0,0,7,0,9,5,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b94839344f34518828c2),(2,p 0x6cd5a8a9283913cd24418820c2),(2,p 0xd5ac990838f3491c318818c2)] ?_
  decide +kernel

theorem step30673 : Forces 14 118 11 [1,3,10,0,0,0,7,0,9,5,0,6,2] [] Required := by
  refine collision 0 3 8 10 14 ?_
  decide +kernel

theorem step30674 : Forces 14 118 11 [1,3,0,10,0,0,7,0,9,5,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a86ad254a41c99e39482c518828c2),(1,p 0x6cd5a85ad254a41c99e39482c418820c2)] ?_
  decide +kernel

theorem step56874 : Forces 14 118 12 [1,3,0,0,10,0,7,0,9,5,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c990628f34518828c2),(2,p 0x366ad454941c88e628d24418820c2),(2,p 0x6ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step56875 : Forces 14 118 12 [1,3,11,0,10,0,7,0,9,5,0,6,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step56876 : Forces 14 118 12 [1,3,0,11,10,0,7,0,9,5,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step97645 : Forces 14 118 13 [1,3,0,0,10,11,7,0,9,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step138831 : Forces 14 118 14 [1,3,12,0,10,11,7,0,9,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step138832 : Forces 14 118 14 [1,3,12,13,10,11,7,0,9,5,0,6,2] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step138833 : Forces 14 118 14 [1,3,12,0,10,11,7,13,9,5,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a468a41852082902)] ?_
  decide +kernel

theorem step138834 : Forces 14 118 14 [1,3,12,0,10,11,7,0,9,5,13,6,2] [] Required := by
  refine collision 4 6 10 13 21 ?_
  decide +kernel

theorem step97646 : Forces 14 118 13 [1,3,12,0,10,11,7,0,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step138831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step138832⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138833⟩, True.intro⟩, True.intro⟩, step138834⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97647 : Forces 14 118 13 [1,3,0,12,10,11,7,0,9,5,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step97648 : Forces 14 118 13 [1,3,0,0,10,11,7,12,9,5,0,6,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step97649 : Forces 14 118 13 [1,3,0,0,10,11,7,0,9,5,12,6,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step56877 : Forces 14 118 12 [1,3,0,0,10,11,7,0,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step97645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97646⟩, step97647⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97648⟩, True.intro⟩, True.intro⟩, step97649⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56878 : Forces 14 118 12 [1,3,0,0,10,0,7,11,9,5,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x1b356a1ab48b5a0a90628f2c518828c2)] ?_
  decide +kernel

theorem step56879 : Forces 14 118 12 [1,3,0,0,10,0,7,0,9,5,11,6,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step30675 : Forces 14 118 11 [1,3,0,0,10,0,7,0,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step56874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56875⟩, step56876⟩, True.intro⟩, step56877⟩, True.intro⟩, step56878⟩, True.intro⟩, True.intro⟩, step56879⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56880 : Forces 14 118 12 [1,3,0,0,0,10,7,0,9,5,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c4a0c44f34518828c2),(2,p 0x366ad454941c420c3cd24418820c2),(2,p 0x356b26420e3491c318818c2)] ?_
  decide +kernel

theorem step56881 : Forces 14 118 12 [1,3,11,0,0,10,7,0,9,5,0,6,2] [] Required := by
  refine collision 1 3 8 10 14 ?_
  decide +kernel

theorem step56882 : Forces 14 118 12 [1,3,0,11,0,10,7,0,9,5,0,6,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e29061e39482c518828c2)] ?_
  decide +kernel

theorem step97650 : Forces 14 118 13 [1,3,0,0,11,10,7,0,9,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step138835 : Forces 14 118 14 [1,3,12,0,11,10,7,0,9,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step138836 : Forces 14 118 14 [1,3,12,13,11,10,7,0,9,5,0,6,2] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step138837 : Forces 14 118 14 [1,3,12,0,11,10,7,13,9,5,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a468a41852082902)] ?_
  decide +kernel

theorem step138838 : Forces 14 118 14 [1,3,12,0,11,10,7,0,9,5,13,6,2] [] Required := by
  refine collision 4 6 10 13 21 ?_
  decide +kernel

theorem step97651 : Forces 14 118 13 [1,3,12,0,11,10,7,0,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step138835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step138836⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138837⟩, True.intro⟩, True.intro⟩, step138838⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97652 : Forces 14 118 13 [1,3,0,12,11,10,7,0,9,5,0,6,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step97653 : Forces 14 118 13 [1,3,0,0,11,10,7,12,9,5,0,6,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step97654 : Forces 14 118 13 [1,3,0,0,11,10,7,0,9,5,12,6,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step56883 : Forces 14 118 12 [1,3,0,0,11,10,7,0,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step97650 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97651⟩, step97652⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97653⟩, True.intro⟩, True.intro⟩, step97654⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56884 : Forces 14 118 12 [1,3,0,0,0,10,7,11,9,5,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad044f2c518828c2)] ?_
  decide +kernel

theorem step56885 : Forces 14 118 12 [1,3,0,0,0,10,7,0,9,5,11,6,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step30676 : Forces 14 118 11 [1,3,0,0,0,10,7,0,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step56880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56881⟩, step56882⟩, step56883⟩, True.intro⟩, True.intro⟩, step56884⟩, True.intro⟩, True.intro⟩, step56885⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30677 : Forces 14 118 11 [1,3,0,0,0,0,7,10,9,5,0,6,2] [] Required := by
  refine priced 10000 [(417,p 0x366ad4356916b4154cf2c518828c2),(416,p 0x366ad4356916b41344d2c518828c2),(417,p 0xd96b5113cb24418820c2)] ?_
  decide +kernel

theorem step30678 : Forces 14 118 11 [1,3,0,0,0,0,7,0,9,5,10,6,2] [] Required := by
  refine priced 58 [(4,p 0xb94839344f34518828c2),(2,p 0xa9283913cd24418820c2),(2,p 0x990838f3491c318818c2)] ?_
  decide +kernel

theorem step16599 : Forces 14 118 10 [1,3,0,0,0,0,7,0,9,5,0,6,2] [] Required := by
  refine splitGap ?_ step30672 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30673⟩, step30674⟩, step30675⟩, step30676⟩, True.intro⟩, step30677⟩, True.intro⟩, True.intro⟩, step30678⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step16600 : Forces 14 118 10 [1,3,0,0,0,0,7,0,0,5,9,6,2] [] Required := by
  refine priced 3 [(1,p 0x2a990838f34b1c318818c2)] ?_
  decide +kernel

theorem step16601 : Forces 14 118 10 [1,3,0,0,0,0,0,7,0,5,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x1b356a365a5055344f34518828c2),(2,p 0x1b356a2a52504d13cd24418820c2),(2,p 0x356b264a5044f3491c318818c2)] ?_
  decide +kernel

theorem step30679 : Forces 14 118 11 [1,3,9,0,0,0,0,7,0,5,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a9a278c41852082902),(2,p 0xd9ab51529282689e68841842082102),(2,p 0x1ab59325282279a2108)] ?_
  decide +kernel

theorem step30680 : Forces 14 118 11 [1,3,9,10,0,0,0,7,0,5,0,6,2] [] Required := by
  refine priced 10000 [(405,p 0x6cd5a8b96941544f18a40a51852882942),(541,p 0x6cd5a8a94941544f18a40a51852882942),(135,p 0xd9ab51529282689e3148),(405,p 0xd9ab51529282689a2948),(271,p 0x16b5952528226962948)] ?_
  decide +kernel

theorem step56886 : Forces 14 118 12 [1,3,9,0,10,0,0,7,0,5,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c831478c41852082902),(2,p 0x6cd5a8a94941344731468841842082102),(2,p 0xd5ac99294113c63142108)] ?_
  decide +kernel

theorem step56887 : Forces 14 118 12 [1,3,9,11,10,0,0,7,0,5,0,6,2] [] Required := by
  refine priced 10001 [(9,p 0x366ad46cd4a0baa518a1cc40c61863083182),(32,p 0x366ad46cc4a0baa518a1cc40c61863083182),(21,p 0x1b356a3662505d528c50e620630c3184),(9,p 0x1b356a36625055520c50e620630c3184),(22,p 0x1b356a365a5055520c50e620630c3184),(9,p 0x1b356a365a5055320c50e620630c3184),(459,p 0xd9ab51b2d282a99062873103186),(22,p 0xd9ab51b29282a99062873103186),(9,p 0xd9ab51b29282a99062863103186),(70,p 0x6cd5a8b9494154483143188),(168,p 0x6cd5a8a9494134473143188),(69,p 0x366ad454a4a09a2398a),(343,p 0x366ad454a4a08a2398a),(57,p 0xa4a479e318a)] ?_
  decide +kernel

theorem step164465 : Forces 14 118 15 [1,3,9,0,10,11,0,7,0,5,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step164466 : Forces 14 118 15 [1,3,9,14,10,11,0,7,0,5,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x1b356a2a52504c839839ca)] ?_
  decide +kernel

theorem step164467 : Forces 14 118 15 [1,3,9,0,10,11,14,7,0,5,0,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step164468 : Forces 14 118 15 [1,3,9,0,10,11,0,7,14,5,0,6,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step164469 : Forces 14 118 15 [1,3,9,0,10,11,0,7,0,5,14,6,2] [] Required := by
  refine priced 5 [(1,p 0x5ca4a0890730739458841842082102)] ?_
  decide +kernel

theorem step138839 : Forces 14 118 14 [1,3,9,0,10,11,0,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step164465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step164466⟩, True.intro⟩, True.intro⟩, step164467⟩, True.intro⟩, step164468⟩, True.intro⟩, step164469⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97655 : Forces 14 118 13 [1,3,9,0,10,11,0,7,0,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step138839
  decide +kernel

theorem step56888 : Forces 14 118 12 [1,3,9,0,10,11,0,7,0,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step97655
  decide +kernel

theorem step164470 : Forces 14 118 15 [1,3,9,0,10,0,11,7,0,5,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step164471 : Forces 14 118 15 [1,3,9,14,10,0,11,7,0,5,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a04a4e4473143188)] ?_
  decide +kernel

theorem step175247 : Forces 14 118 16 [1,3,9,0,10,14,11,7,0,5,0,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step175248 : Forces 14 118 16 [1,3,9,15,10,14,11,7,0,5,0,6,2] [] Required := by
  refine collision 3 5 5 7 25 ?_
  decide +kernel

theorem step181740 : Forces 14 118 17 [1,3,9,0,10,14,11,7,15,5,0,6,2] [16] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step181741 : Forces 14 118 17 [1,3,9,16,10,14,11,7,15,5,0,6,2] [] Required := by
  refine collision 1 5 6 10 38 ?_
  decide +kernel

theorem step181742 : Forces 14 118 17 [1,3,9,0,10,14,11,7,15,5,16,6,2] [] Required := by
  refine collision 4 6 10 13 24 ?_
  decide +kernel

theorem step175249 : Forces 14 118 16 [1,3,9,0,10,14,11,7,15,5,0,6,2] [] Required := by
  refine splitGap ?_ step181740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step181741⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181742⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step175250 : Forces 14 118 16 [1,3,9,0,10,14,11,7,0,5,15,6,2] [] Required := by
  refine priced 5 [(1,p 0xa94940949c58841842082102)] ?_
  decide +kernel

theorem step164472 : Forces 14 118 15 [1,3,9,0,10,14,11,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step175247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step175248⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step175249⟩, True.intro⟩, step175250⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164473 : Forces 14 118 15 [1,3,9,0,10,0,11,7,14,5,0,6,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad044831468a41852082902)] ?_
  decide +kernel

theorem step164474 : Forces 14 118 15 [1,3,9,0,10,0,11,7,0,5,14,6,2] [] Required := by
  refine priced 6 [(1,p 0x5ca4a04a4e44731458841842082102)] ?_
  decide +kernel

theorem step138840 : Forces 14 118 14 [1,3,9,0,10,0,11,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step164470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step164471⟩, True.intro⟩, step164472⟩, True.intro⟩, True.intro⟩, step164473⟩, True.intro⟩, step164474⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97656 : Forces 14 118 13 [1,3,9,0,10,0,11,7,0,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step138840
  decide +kernel

theorem step56889 : Forces 14 118 12 [1,3,9,0,10,0,11,7,0,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step97656
  decide +kernel

theorem step56890 : Forces 14 118 12 [1,3,9,0,10,0,0,7,11,5,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c831468a41852082902),(1,p 0x3c63182108)] ?_
  decide +kernel

theorem step56891 : Forces 14 118 12 [1,3,9,0,10,0,0,7,0,5,11,6,2] [] Required := by
  refine priced 5 [(1,p 0xb9494113c631458841842082102),(2,p 0x39ce)] ?_
  decide +kernel

theorem step30681 : Forces 14 118 11 [1,3,9,0,10,0,0,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step56886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step56887⟩, True.intro⟩, step56888⟩, step56889⟩, True.intro⟩, step56890⟩, True.intro⟩, step56891⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56892 : Forces 14 118 12 [1,3,9,0,0,10,0,7,0,5,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e62278c41852082902),(2,p 0x6cd5a8a94941320e61e68841842082102),(2,p 0xd5ac99294111ce61a2108)] ?_
  decide +kernel

theorem step56893 : Forces 14 118 12 [1,3,9,11,0,10,0,7,0,5,0,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x6cd5a8a94941120e61a3148),(3333,p 0x12948739c294a)] ?_
  decide +kernel

theorem step164475 : Forces 14 118 15 [1,3,9,0,11,10,0,7,0,5,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step164476 : Forces 14 118 15 [1,3,9,14,11,10,0,7,0,5,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x1b356a2a52504c839839ca)] ?_
  decide +kernel

theorem step164477 : Forces 14 118 15 [1,3,9,0,11,10,14,7,0,5,0,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step164478 : Forces 14 118 15 [1,3,9,0,11,10,0,7,14,5,0,6,2] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step164479 : Forces 14 118 15 [1,3,9,0,11,10,0,7,0,5,14,6,2] [] Required := by
  refine priced 5 [(1,p 0x5ca4a0890730739458841842082102)] ?_
  decide +kernel

theorem step138841 : Forces 14 118 14 [1,3,9,0,11,10,0,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step164475 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step164476⟩, True.intro⟩, True.intro⟩, step164477⟩, True.intro⟩, step164478⟩, True.intro⟩, step164479⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97657 : Forces 14 118 13 [1,3,9,0,11,10,0,7,0,5,0,6,2] [] Required := by
  refine advance 0 3 ?_ step138841
  decide +kernel

theorem step56894 : Forces 14 118 12 [1,3,9,0,11,10,0,7,0,5,0,6,2] [] Required := by
  refine advance 1 3 ?_ step97657
  decide +kernel

theorem step56895 : Forces 14 118 12 [1,3,9,0,0,10,11,7,0,5,0,6,2] [] Required := by
  refine priced 10002 [(1667,p 0xd9ab51529281e58841842082102),(1666,p 0x2529162108),(1667,p 0x94a4294a)] ?_
  decide +kernel

theorem step56896 : Forces 14 118 12 [1,3,9,0,0,10,0,7,11,5,0,6,2] [] Required := by
  refine priced 9997 [(294,p 0x366ad435691ab41528e62278c41862083102),(588,p 0x366ad4356918b41528e62268a41852082902),(883,p 0x1ce7162108)] ?_
  decide +kernel

theorem step56897 : Forces 14 118 12 [1,3,9,0,0,10,0,7,0,5,11,6,2] [] Required := by
  refine priced 10001 [(833,p 0xb94941320e61e68841842082102),(834,p 0xa9494111ce61a58841842082102),(833,p 0x99294111ce61a2108)] ?_
  decide +kernel

theorem step30682 : Forces 14 118 11 [1,3,9,0,0,10,0,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step56892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step56893⟩, step56894⟩, True.intro⟩, step56895⟩, True.intro⟩, step56896⟩, True.intro⟩, step56897⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30683 : Forces 14 118 11 [1,3,9,0,0,0,10,7,0,5,0,6,2] [] Required := by
  refine priced 10002 [(1667,p 0x6cd5a8a94940949c89e58a41842082102),(1666,p 0x25291a294a)] ?_
  decide +kernel

theorem step30684 : Forces 14 118 11 [1,3,9,0,0,0,0,7,10,5,0,6,2] [] Required := by
  refine priced 9998 [(833,p 0x6cd5a86ad22d682aaa268a41852082902),(834,p 0x2d6b226962108),(833,p 0xb5ac6962108),(833,p 0x6962108)] ?_
  decide +kernel

theorem step30685 : Forces 14 118 11 [1,3,9,0,0,0,0,7,0,5,10,6,2] [] Required := by
  refine priced 10000 [(690,p 0x1729282689e68841842082102),(344,p 0x1529282689e68841842082102),(690,p 0x1529282679a58841842082102),(345,p 0x1325282279a2108)] ?_
  decide +kernel

theorem step16602 : Forces 14 118 10 [1,3,9,0,0,0,0,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step30679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step30680⟩, step30681⟩, step30682⟩, step30683⟩, True.intro⟩, step30684⟩, True.intro⟩, step30685⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30686 : Forces 14 118 11 [1,3,0,9,0,0,0,7,0,5,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d282a9a2394834518828c2),(2,p 0xd9ab51529282689e314824418820c2),(2,p 0x6ad64c94a089e314a1c318818c2)] ?_
  decide +kernel

theorem step30687 : Forces 14 118 11 [1,3,10,9,0,0,0,7,0,5,0,6,2] [] Required := by
  refine priced 10000 [(405,p 0x6cd5a8b96941544f18a40a51852882942),(541,p 0x6cd5a8a94941544f18a40a51852882942),(135,p 0xd9ab51529282689e3148),(405,p 0xd9ab51529282689a2948),(271,p 0x16b5952528226962948)] ?_
  decide +kernel

theorem step56898 : Forces 14 118 12 [1,3,0,9,10,0,0,7,0,5,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d9694154c8314398834518828c2),(2,p 0x6cd5a8a949413447314318824418820c2),(2,p 0x6ad64c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step56899 : Forces 14 118 12 [1,3,11,9,10,0,0,7,0,5,0,6,2] [] Required := by
  refine priced 10001 [(9,p 0x366ad46cd4a0baa518a1cc40c61863083182),(32,p 0x366ad46cc4a0baa518a1cc40c61863083182),(21,p 0x1b356a3662505d528c50e620630c3184),(9,p 0x1b356a36625055520c50e620630c3184),(22,p 0x1b356a365a5055520c50e620630c3184),(9,p 0x1b356a365a5055320c50e620630c3184),(459,p 0xd9ab51b2d282a99062873103186),(22,p 0xd9ab51b29282a99062873103186),(9,p 0xd9ab51b29282a99062863103186),(70,p 0x6cd5a8b9494154483143188),(168,p 0x6cd5a8a9494134473143188),(69,p 0x366ad454a4a09a2398a),(343,p 0x366ad454a4a08a2398a),(57,p 0xa4a479e318a)] ?_
  decide +kernel

theorem step97658 : Forces 14 118 13 [1,3,0,9,10,11,0,7,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step97659 : Forces 14 118 13 [1,3,12,9,10,11,0,7,0,5,0,6,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step97660 : Forces 14 118 13 [1,3,0,9,10,11,12,7,0,5,0,6,2] [] Required := by
  refine collision 3 5 6 8 19 ?_
  decide +kernel

theorem step97661 : Forces 14 118 13 [1,3,0,9,10,11,0,7,12,5,0,6,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step97662 : Forces 14 118 13 [1,3,0,9,10,11,0,7,0,5,12,6,2] [] Required := by
  refine priced 9999 [(833,p 0x6cb4a0a90730839439c82c518828c2),(417,p 0x1529282241cc24418820c2)] ?_
  decide +kernel

theorem step56900 : Forces 14 118 12 [1,3,0,9,10,11,0,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97658 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97659⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97660⟩, True.intro⟩, step97661⟩, True.intro⟩, step97662⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97663 : Forces 14 118 13 [1,3,0,9,10,0,11,7,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step97664 : Forces 14 118 13 [1,3,12,9,10,0,11,7,0,5,0,6,2] [] Required := by
  refine priced 10003 [(31,p 0x6cd5a8d96940a49ca9062873103186),(550,p 0x6cd5a8d96940a49c99062873103186),(31,p 0x366ad46ca4a0524e4c83143188),(168,p 0x366ad464a4a04a4e4473143188),(321,p 0x366ad454a4a04a4e4473143188),(107,p 0xd9ab515292822398a),(31,p 0xa4a4398c),(382,p 0x318c)] ?_
  decide +kernel

theorem step138842 : Forces 14 118 14 [1,3,0,9,10,12,11,7,0,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step138843 : Forces 14 118 14 [1,3,13,9,10,12,11,7,0,5,0,6,2] [] Required := by
  refine collision 2 4 4 6 22 ?_
  decide +kernel

theorem step138844 : Forces 14 118 14 [1,3,0,9,10,12,11,7,13,5,0,6,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step138845 : Forces 14 118 14 [1,3,0,9,10,12,11,7,0,5,13,6,2] [] Required := by
  refine collision 3 5 10 12 19 ?_
  decide +kernel

theorem step97665 : Forces 14 118 13 [1,3,0,9,10,12,11,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step138842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138843⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138844⟩, True.intro⟩, step138845⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97666 : Forces 14 118 13 [1,3,0,9,10,0,11,7,12,5,0,6,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step97667 : Forces 14 118 13 [1,3,0,9,10,0,11,7,0,5,12,6,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step56901 : Forces 14 118 12 [1,3,0,9,10,0,11,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97663 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97664⟩, True.intro⟩, True.intro⟩, step97665⟩, True.intro⟩, True.intro⟩, step97666⟩, True.intro⟩, step97667⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56902 : Forces 14 118 12 [1,3,0,9,10,0,0,7,11,5,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x366ad4356916b4154c8314398834518828c2)] ?_
  decide +kernel

theorem step56903 : Forces 14 118 12 [1,3,0,9,10,0,0,7,0,5,11,6,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step30688 : Forces 14 118 11 [1,3,0,9,10,0,0,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step56898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56899⟩, True.intro⟩, True.intro⟩, step56900⟩, step56901⟩, True.intro⟩, step56902⟩, True.intro⟩, step56903⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56904 : Forces 14 118 12 [1,3,0,9,0,10,0,7,0,5,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e622394834518828c2),(2,p 0x6cd5a8a94941320e61e314824418820c2),(2,p 0x356b264a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step56905 : Forces 14 118 12 [1,3,11,9,0,10,0,7,0,5,0,6,2] [] Required := by
  refine priced 10001 [(270,p 0x366ad46cb4a0a9473111ca40c51862883142),(271,p 0x366ad454a4a0990730f18a40a51852882942),(135,p 0xd9ab51529282241cc3462902946),(1216,p 0x6cb5a8a94941120e61a2948)] ?_
  decide +kernel

theorem step97668 : Forces 14 118 13 [1,3,0,9,11,10,0,7,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c834518828c2),(2,p 0x1b356a2a52504c839839ca24418820c2),(2,p 0x1ab59325282239cc1c318818c2)] ?_
  decide +kernel

theorem step97669 : Forces 14 118 13 [1,3,12,9,11,10,0,7,0,5,0,6,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step138846 : Forces 14 118 14 [1,3,0,9,11,10,12,7,0,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step138847 : Forces 14 118 14 [1,3,13,9,11,10,12,7,0,5,0,6,2] [] Required := by
  refine collision 2 4 5 7 22 ?_
  decide +kernel

theorem step138848 : Forces 14 118 14 [1,3,0,9,11,10,12,7,13,5,0,6,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step138849 : Forces 14 118 14 [1,3,0,9,11,10,12,7,0,5,13,6,2] [] Required := by
  refine collision 4 6 10 13 21 ?_
  decide +kernel

theorem step97670 : Forces 14 118 13 [1,3,0,9,11,10,12,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step138846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138847⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138848⟩, True.intro⟩, step138849⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97671 : Forces 14 118 13 [1,3,0,9,11,10,0,7,12,5,0,6,2] [] Required := by
  refine priced 9997 [(625,p 0x1b356a1ab48d5a0a94730939441c834618830c2),(208,p 0xd9ab50d5a46ad054939841ca34618830c2)] ?_
  decide +kernel

theorem step97672 : Forces 14 118 13 [1,3,0,9,11,10,0,7,0,5,12,6,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step56906 : Forces 14 118 12 [1,3,0,9,11,10,0,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97668 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97669⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97670⟩, True.intro⟩, step97671⟩, True.intro⟩, step97672⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97673 : Forces 14 118 13 [1,3,0,9,0,10,11,7,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step97674 : Forces 14 118 13 [1,3,12,9,0,10,11,7,0,5,0,6,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step97675 : Forces 14 118 13 [1,3,0,9,12,10,11,7,0,5,0,6,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step97676 : Forces 14 118 13 [1,3,0,9,0,10,11,7,12,5,0,6,2] [] Required := by
  refine priced 17 [(1,p 0x6cd5a86ad22d6822394834518828c2),(1,p 0x366ad42d691e31482c418820c2)] ?_
  decide +kernel

theorem step97677 : Forces 14 118 13 [1,3,0,9,0,10,11,7,0,5,12,6,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step56907 : Forces 14 118 12 [1,3,0,9,0,10,11,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97673 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97674⟩, True.intro⟩, step97675⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97676⟩, True.intro⟩, step97677⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56908 : Forces 14 118 12 [1,3,0,9,0,10,0,7,11,5,0,6,2] [] Required := by
  refine priced 42 [(3,p 0x366ad435691ab41528e622394834618830c2),(1,p 0xd9ab51320e61a294824418820c2)] ?_
  decide +kernel

theorem step56909 : Forces 14 118 12 [1,3,0,9,0,10,0,7,0,5,11,6,2] [] Required := by
  refine priced 10002 [(833,p 0xc94941320e61e314824418820c2),(834,p 0xb94941120e61e314824418820c2),(833,p 0x739c294a)] ?_
  decide +kernel

theorem step30689 : Forces 14 118 11 [1,3,0,9,0,10,0,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step56904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56905⟩, True.intro⟩, step56906⟩, True.intro⟩, step56907⟩, True.intro⟩, step56908⟩, True.intro⟩, step56909⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56910 : Forces 14 118 12 [1,3,0,9,0,0,10,7,0,5,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a2394834518828c2),(2,p 0x6cd5a8a94940949c89e314824418820c2),(2,p 0x1ab59325281e314a1c318818c2)] ?_
  decide +kernel

theorem step56911 : Forces 14 118 12 [1,3,11,9,0,0,10,7,0,5,0,6,2] [] Required := by
  refine priced 9998 [(1111,p 0x366ad45ca4a0524e44f18a40a51852882942),(370,p 0x6cd5a8a94940a49c89a2948)] ?_
  decide +kernel

theorem step97678 : Forces 14 118 13 [1,3,0,9,11,0,10,7,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step97679 : Forces 14 118 13 [1,3,12,9,11,0,10,7,0,5,0,6,2] [] Required := by
  refine priced 10003 [(31,p 0x6cd5a8d96940a49ca9062873103186),(550,p 0x6cd5a8d96940a49c99062873103186),(31,p 0x366ad46ca4a0524e4c83143188),(168,p 0x366ad464a4a04a4e4473143188),(321,p 0x366ad454a4a04a4e4473143188),(107,p 0xd9ab515292822398a),(31,p 0xa4a4398c),(382,p 0x318c)] ?_
  decide +kernel

theorem step138850 : Forces 14 118 14 [1,3,0,9,11,12,10,7,0,5,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step138851 : Forces 14 118 14 [1,3,13,9,11,12,10,7,0,5,0,6,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step138852 : Forces 14 118 14 [1,3,0,9,11,12,10,7,13,5,0,6,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step164480 : Forces 14 118 15 [1,3,0,9,11,12,10,7,0,5,13,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd96940a49c4a4c34518828c2),(2,p 0x54a4a04a4e24418820c2),(2,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step164481 : Forces 14 118 15 [1,3,14,9,11,12,10,7,0,5,13,6,2] [] Required := by
  refine collision 1 4 9 13 26 ?_
  decide +kernel

theorem step164482 : Forces 14 118 15 [1,3,0,9,11,12,10,7,14,5,13,6,2] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step138853 : Forces 14 118 14 [1,3,0,9,11,12,10,7,0,5,13,6,2] [] Required := by
  refine splitGap ?_ step164480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step164481⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step164482⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97680 : Forces 14 118 13 [1,3,0,9,11,12,10,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step138850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step138851⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step138852⟩, True.intro⟩, step138853⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97681 : Forces 14 118 13 [1,3,0,9,11,0,10,7,12,5,0,6,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step97682 : Forces 14 118 13 [1,3,0,9,11,0,10,7,0,5,12,6,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step56912 : Forces 14 118 12 [1,3,0,9,11,0,10,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97679⟩, True.intro⟩, True.intro⟩, step97680⟩, True.intro⟩, True.intro⟩, step97681⟩, True.intro⟩, step97682⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97683 : Forces 14 118 13 [1,3,0,9,0,11,10,7,0,5,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e252622394834518828c2),(2,p 0x1b356a2a525025271e314824418820c2),(2,p 0x6ad64c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step97684 : Forces 14 118 13 [1,3,12,9,0,11,10,7,0,5,0,6,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step97685 : Forces 14 118 13 [1,3,0,9,12,11,10,7,0,5,0,6,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step97686 : Forces 14 118 13 [1,3,0,9,0,11,10,7,12,5,0,6,2] [] Required := by
  refine collision 6 8 8 10 17 ?_
  decide +kernel

theorem step97687 : Forces 14 118 13 [1,3,0,9,0,11,10,7,0,5,12,6,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step56913 : Forces 14 118 12 [1,3,0,9,0,11,10,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step97683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97684⟩, True.intro⟩, step97685⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97686⟩, True.intro⟩, step97687⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56914 : Forces 14 118 12 [1,3,0,9,0,0,10,7,11,5,0,6,2] [] Required := by
  refine priced 10000 [(769,p 0x1b356a1ab48b5a0aa2394834518828c2),(110,p 0xd9ab50b5a489e31482c518828c2),(220,p 0xd9ab50b5a489a294824418820c2)] ?_
  decide +kernel

theorem step56915 : Forces 14 118 12 [1,3,0,9,0,0,10,7,0,5,11,6,2] [] Required := by
  refine collision 6 8 10 12 17 ?_
  decide +kernel

theorem step30690 : Forces 14 118 11 [1,3,0,9,0,0,10,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step56910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step56911⟩, True.intro⟩, step56912⟩, step56913⟩, True.intro⟩, True.intro⟩, step56914⟩, True.intro⟩, step56915⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30691 : Forces 14 118 11 [1,3,0,9,0,0,0,7,10,5,0,6,2] [] Required := by
  refine priced 10002 [(313,p 0x6cd5a86ad235682aaa2414834618830c2),(156,p 0x6cd5a86ad235682aaa2414834518828c2),(312,p 0x6cd5a86ad22d682a9a231482c518828c2),(313,p 0x1b2d6a2689a294824418820c2)] ?_
  decide +kernel

theorem step30692 : Forces 14 118 11 [1,3,0,9,0,0,0,7,0,5,10,6,2] [] Required := by
  refine priced 9997 [(270,p 0x1b35282a9a2414834518828c2),(811,p 0x1729282689e31482c418820c2),(270,p 0x1729282689e314824418820c2),(541,p 0x79a294a)] ?_
  decide +kernel

theorem step16603 : Forces 14 118 10 [1,3,0,9,0,0,0,7,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step30686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30687⟩, True.intro⟩, step30688⟩, step30689⟩, step30690⟩, True.intro⟩, step30691⟩, True.intro⟩, step30692⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
