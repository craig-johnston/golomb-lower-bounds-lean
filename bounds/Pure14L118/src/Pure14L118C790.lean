import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step38025 : Forces 14 118 11 [1,6,0,0,4,9,0,0,0,8,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5d524e610728f34518828c2),(2,p 0xd9ab51555320e60e728d24418820c2),(2,p 0xd5ac9a688e73091c318818c2)] ?_
  decide +kernel

theorem step71904 : Forces 14 118 12 [1,6,10,0,4,9,0,0,0,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839478c41852082902),(2,p 0x6cd5a8aaa990730739468841842082102),(2,p 0x6ad64d34473982108)] ?_
  decide +kernel

theorem step71905 : Forces 14 118 12 [1,6,10,11,4,9,0,0,0,8,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839439c8),(2,p 0x366ad45554c839839ca),(2,p 0x356b269a239cc)] ?_
  decide +kernel

theorem step118829 : Forces 14 118 13 [1,6,10,0,4,9,11,0,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step118830 : Forces 14 118 13 [1,6,10,12,4,9,11,0,0,8,0,3,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step169968 : Forces 14 118 15 [1,6,10,0,4,9,11,12,0,8,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step169969 : Forces 14 118 15 [1,6,10,14,4,9,11,12,0,8,0,3,2] [] Required := by
  refine collision 2 4 4 7 24 ?_
  decide +kernel

theorem step178767 : Forces 14 118 16 [1,6,10,0,4,9,11,12,14,8,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step178768 : Forces 14 118 16 [1,6,10,15,4,9,11,12,14,8,0,3,2] [] Required := by
  refine collision 0 6 6 10 45 ?_
  decide +kernel

theorem step178769 : Forces 14 118 16 [1,6,10,0,4,9,11,12,14,8,15,3,2] [] Required := by
  refine collision 5 7 10 13 20 ?_
  decide +kernel

theorem step169970 : Forces 14 118 15 [1,6,10,0,4,9,11,12,14,8,0,3,2] [] Required := by
  refine splitGap ?_ step178767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178768⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178769⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169971 : Forces 14 118 15 [1,6,10,0,4,9,11,12,0,8,14,3,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step153263 : Forces 14 118 14 [1,6,10,0,4,9,11,12,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step169968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169969⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169970⟩, True.intro⟩, step169971⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118831 : Forces 14 118 13 [1,6,10,0,4,9,11,12,0,8,0,3,2] [] Required := by
  refine advance 4 6 ?_ step153263
  decide +kernel

theorem step118832 : Forces 14 118 13 [1,6,10,0,4,9,11,0,12,8,0,3,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step118833 : Forces 14 118 13 [1,6,10,0,4,9,11,0,0,8,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step71906 : Forces 14 118 12 [1,6,10,0,4,9,11,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step118829 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118830⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118831⟩, step118832⟩, True.intro⟩, step118833⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118834 : Forces 14 118 13 [1,6,10,0,4,9,0,11,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step118835 : Forces 14 118 13 [1,6,10,12,4,9,0,11,0,8,0,3,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step169972 : Forces 14 118 15 [1,6,10,0,4,9,12,11,0,8,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step169973 : Forces 14 118 15 [1,6,10,14,4,9,12,11,0,8,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c),(2,p 0x366ad454a4a04a4e),(2,p 0x356b264a50)] ?_
  decide +kernel

theorem step169974 : Forces 14 118 15 [1,6,10,0,4,9,12,11,14,8,0,3,2] [] Required := by
  refine collision 4 7 7 9 25 ?_
  decide +kernel

theorem step169975 : Forces 14 118 15 [1,6,10,0,4,9,12,11,0,8,14,3,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step153264 : Forces 14 118 14 [1,6,10,0,4,9,12,11,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step169972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169973⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169974⟩, True.intro⟩, step169975⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118836 : Forces 14 118 13 [1,6,10,0,4,9,12,11,0,8,0,3,2] [] Required := by
  refine advance 4 6 ?_ step153264
  decide +kernel

theorem step169976 : Forces 14 118 15 [1,6,10,0,4,9,0,11,12,8,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step169977 : Forces 14 118 15 [1,6,10,14,4,9,0,11,12,8,0,3,2] [] Required := by
  refine collision 0 4 7 10 31 ?_
  decide +kernel

theorem step169978 : Forces 14 118 15 [1,6,10,0,4,9,14,11,12,8,0,3,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step169979 : Forces 14 118 15 [1,6,10,0,4,9,0,11,12,8,14,3,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step153265 : Forces 14 118 14 [1,6,10,0,4,9,0,11,12,8,0,3,2] [] Required := by
  refine splitGap ?_ step169976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169977⟩, True.intro⟩, True.intro⟩, step169978⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169979⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118837 : Forces 14 118 13 [1,6,10,0,4,9,0,11,12,8,0,3,2] [] Required := by
  refine advance 4 6 ?_ step153265
  decide +kernel

theorem step118838 : Forces 14 118 13 [1,6,10,0,4,9,0,11,0,8,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step71907 : Forces 14 118 12 [1,6,10,0,4,9,0,11,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step118834 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118835⟩, True.intro⟩, True.intro⟩, step118836⟩, True.intro⟩, step118837⟩, True.intro⟩, step118838⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118839 : Forces 14 118 13 [1,6,10,0,4,9,0,0,11,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692ea92730839478c41852082902),(2,p 0x1b356a2a990730739468841842082102),(2,p 0x1ab5934473982108)] ?_
  decide +kernel

theorem step118840 : Forces 14 118 13 [1,6,10,12,4,9,0,0,11,8,0,3,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step169980 : Forces 14 118 15 [1,6,10,0,4,9,12,0,11,8,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step169981 : Forces 14 118 15 [1,6,10,14,4,9,12,0,11,8,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a4b948389418420a),(2,p 0x366ad454941c420c),(2,p 0x356b26420e)] ?_
  decide +kernel

theorem step169982 : Forces 14 118 15 [1,6,10,0,4,9,12,14,11,8,0,3,2] [] Required := by
  refine collision 4 7 7 9 25 ?_
  decide +kernel

theorem step169983 : Forces 14 118 15 [1,6,10,0,4,9,12,0,11,8,14,3,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step153266 : Forces 14 118 14 [1,6,10,0,4,9,12,0,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step169980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169981⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169982⟩, True.intro⟩, True.intro⟩, step169983⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118841 : Forces 14 118 13 [1,6,10,0,4,9,12,0,11,8,0,3,2] [] Required := by
  refine advance 4 6 ?_ step153266
  decide +kernel

theorem step169984 : Forces 14 118 15 [1,6,10,0,4,9,0,12,11,8,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step169985 : Forces 14 118 15 [1,6,10,14,4,9,0,12,11,8,0,3,2] [] Required := by
  refine collision 0 4 7 10 31 ?_
  decide +kernel

theorem step169986 : Forces 14 118 15 [1,6,10,0,4,9,14,12,11,8,0,3,2] [] Required := by
  refine collision 5 7 7 9 23 ?_
  decide +kernel

theorem step169987 : Forces 14 118 15 [1,6,10,0,4,9,0,12,11,8,14,3,2] [] Required := by
  refine collision 8 10 10 13 19 ?_
  decide +kernel

theorem step153267 : Forces 14 118 14 [1,6,10,0,4,9,0,12,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step169984 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169985⟩, True.intro⟩, True.intro⟩, step169986⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169987⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118842 : Forces 14 118 13 [1,6,10,0,4,9,0,12,11,8,0,3,2] [] Required := by
  refine advance 4 6 ?_ step153267
  decide +kernel

theorem step118843 : Forces 14 118 13 [1,6,10,0,4,9,0,0,11,8,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step71908 : Forces 14 118 12 [1,6,10,0,4,9,0,0,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step118839 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118840⟩, True.intro⟩, True.intro⟩, step118841⟩, step118842⟩, True.intro⟩, True.intro⟩, step118843⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71909 : Forces 14 118 12 [1,6,10,0,4,9,0,0,0,8,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step38026 : Forces 14 118 11 [1,6,10,0,4,9,0,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step71904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step71905⟩, True.intro⟩, True.intro⟩, step71906⟩, step71907⟩, step71908⟩, True.intro⟩, step71909⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38027 : Forces 14 118 11 [1,6,0,10,4,9,0,0,0,8,0,3,2] [] Required := by
  refine priced 10001 [(667,p 0x6cd5a8daea92730839439c834518828c2),(333,p 0x6cd5a8daa990730839439c834518828c2),(167,p 0x316b2239ce)] ?_
  decide +kernel

theorem step71910 : Forces 14 118 12 [1,6,0,0,4,9,10,0,0,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step118844 : Forces 14 118 13 [1,6,11,0,4,9,10,0,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step118845 : Forces 14 118 13 [1,6,11,12,4,9,10,0,0,8,0,3,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step169988 : Forces 14 118 15 [1,6,11,0,4,9,10,12,0,8,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step169989 : Forces 14 118 15 [1,6,11,14,4,9,10,12,0,8,0,3,2] [] Required := by
  refine collision 1 4 5 8 31 ?_
  decide +kernel

theorem step169990 : Forces 14 118 15 [1,6,11,0,4,9,10,12,14,8,0,3,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step169991 : Forces 14 118 15 [1,6,11,0,4,9,10,12,0,8,14,3,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step153268 : Forces 14 118 14 [1,6,11,0,4,9,10,12,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step169988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169989⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169990⟩, True.intro⟩, step169991⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118846 : Forces 14 118 13 [1,6,11,0,4,9,10,12,0,8,0,3,2] [] Required := by
  refine advance 4 6 ?_ step153268
  decide +kernel

theorem step169992 : Forces 14 118 15 [1,6,11,0,4,9,10,0,12,8,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step169993 : Forces 14 118 15 [1,6,11,14,4,9,10,0,12,8,0,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step178770 : Forces 14 118 16 [1,6,11,0,4,9,10,14,12,8,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step178771 : Forces 14 118 16 [1,6,11,15,4,9,10,14,12,8,0,3,2] [] Required := by
  refine collision 2 4 7 9 26 ?_
  decide +kernel

theorem step178772 : Forces 14 118 16 [1,6,11,0,4,9,10,14,12,8,15,3,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step169994 : Forces 14 118 15 [1,6,11,0,4,9,10,14,12,8,0,3,2] [] Required := by
  refine splitGap ?_ step178770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178771⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178772⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169995 : Forces 14 118 15 [1,6,11,0,4,9,10,0,12,8,14,3,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step153269 : Forces 14 118 14 [1,6,11,0,4,9,10,0,12,8,0,3,2] [] Required := by
  refine splitGap ?_ step169992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169993⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169994⟩, True.intro⟩, True.intro⟩, step169995⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118847 : Forces 14 118 13 [1,6,11,0,4,9,10,0,12,8,0,3,2] [] Required := by
  refine advance 4 6 ?_ step153269
  decide +kernel

theorem step118848 : Forces 14 118 13 [1,6,11,0,4,9,10,0,0,8,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step71911 : Forces 14 118 12 [1,6,11,0,4,9,10,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step118844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118845⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118846⟩, step118847⟩, True.intro⟩, step118848⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71912 : Forces 14 118 12 [1,6,0,11,4,9,10,0,0,8,0,3,2] [] Required := by
  refine priced 10000 [(885,p 0x366ad46d52907128308414420834518828c2),(88,p 0xd9ab51954941c420c2c418820c2),(89,p 0xd9ab5154c841c420c24418820c2),(265,p 0x356b264210)] ?_
  decide +kernel

theorem step118849 : Forces 14 118 13 [1,6,0,0,4,9,10,11,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step118850 : Forces 14 118 13 [1,6,12,0,4,9,10,11,0,8,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step118851 : Forces 14 118 13 [1,6,0,12,4,9,10,11,0,8,0,3,2] [] Required := by
  refine priced 68 [(5,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e2c418820c2),(1,p 0x1b356a2a4a5024318818c2)] ?_
  decide +kernel

theorem step118852 : Forces 14 118 13 [1,6,0,0,4,9,10,11,12,8,0,3,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step118853 : Forces 14 118 13 [1,6,0,0,4,9,10,11,0,8,12,3,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step71913 : Forces 14 118 12 [1,6,0,0,4,9,10,11,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step118849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118850⟩, step118851⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118852⟩, True.intro⟩, step118853⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71914 : Forces 14 118 12 [1,6,0,0,4,9,10,0,11,8,0,3,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step71915 : Forces 14 118 12 [1,6,0,0,4,9,10,0,0,8,11,3,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step38028 : Forces 14 118 11 [1,6,0,0,4,9,10,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step71910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71911⟩, step71912⟩, True.intro⟩, True.intro⟩, True.intro⟩, step71913⟩, step71914⟩, True.intro⟩, step71915⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71916 : Forces 14 118 12 [1,6,0,0,4,9,0,10,0,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96941524e610728f34518828c2),(2,p 0x6cd5a8a94941320e60e728d24418820c2),(2,p 0x6ad64c94a088e73091c318818c2)] ?_
  decide +kernel

theorem step118854 : Forces 14 118 13 [1,6,11,0,4,9,0,10,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step118855 : Forces 14 118 13 [1,6,11,12,4,9,0,10,0,8,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step169996 : Forces 14 118 15 [1,6,11,0,4,9,12,10,0,8,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step169997 : Forces 14 118 15 [1,6,11,14,4,9,12,10,0,8,0,3,2] [] Required := by
  refine collision 1 4 5 8 31 ?_
  decide +kernel

theorem step169998 : Forces 14 118 15 [1,6,11,0,4,9,12,10,14,8,0,3,2] [] Required := by
  refine collision 6 8 8 10 22 ?_
  decide +kernel

theorem step169999 : Forces 14 118 15 [1,6,11,0,4,9,12,10,0,8,14,3,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step153270 : Forces 14 118 14 [1,6,11,0,4,9,12,10,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step169996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step169997⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169998⟩, True.intro⟩, step169999⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118856 : Forces 14 118 13 [1,6,11,0,4,9,12,10,0,8,0,3,2] [] Required := by
  refine advance 4 6 ?_ step153270
  decide +kernel

theorem step170000 : Forces 14 118 15 [1,6,11,0,4,9,0,10,12,8,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step170001 : Forces 14 118 15 [1,6,11,14,4,9,0,10,12,8,0,3,2] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step178773 : Forces 14 118 16 [1,6,11,0,4,9,14,10,12,8,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step178774 : Forces 14 118 16 [1,6,11,15,4,9,14,10,12,8,0,3,2] [] Required := by
  refine collision 2 5 7 10 30 ?_
  decide +kernel

theorem step178775 : Forces 14 118 16 [1,6,11,0,4,9,14,10,12,8,15,3,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step170002 : Forces 14 118 15 [1,6,11,0,4,9,14,10,12,8,0,3,2] [] Required := by
  refine splitGap ?_ step178773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178774⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178775⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170003 : Forces 14 118 15 [1,6,11,0,4,9,0,10,12,8,14,3,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step153271 : Forces 14 118 14 [1,6,11,0,4,9,0,10,12,8,0,3,2] [] Required := by
  refine splitGap ?_ step170000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170001⟩, True.intro⟩, True.intro⟩, step170002⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170003⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118857 : Forces 14 118 13 [1,6,11,0,4,9,0,10,12,8,0,3,2] [] Required := by
  refine advance 4 6 ?_ step153271
  decide +kernel

theorem step118858 : Forces 14 118 13 [1,6,11,0,4,9,0,10,0,8,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step71917 : Forces 14 118 12 [1,6,11,0,4,9,0,10,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step118854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118855⟩, True.intro⟩, True.intro⟩, step118856⟩, True.intro⟩, step118857⟩, True.intro⟩, step118858⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71918 : Forces 14 118 12 [1,6,0,11,4,9,0,10,0,8,0,3,2] [] Required := by
  refine priced 10004 [(541,p 0x366ad46cd4a0a92730939441c834618830c2),(270,p 0x366ad45ca4a0990730839439c82c518828c2),(270,p 0x1b356a2a4a5044839839ca24318818c2)] ?_
  decide +kernel

theorem step118859 : Forces 14 118 13 [1,6,0,0,4,9,11,10,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step170004 : Forces 14 118 15 [1,6,12,0,4,9,11,10,0,8,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step170005 : Forces 14 118 15 [1,6,12,14,4,9,11,10,0,8,0,3,2] [] Required := by
  refine collision 2 5 5 8 30 ?_
  decide +kernel

theorem step170006 : Forces 14 118 15 [1,6,12,0,4,9,11,10,14,8,0,3,2] [] Required := by
  refine collision 4 7 7 9 24 ?_
  decide +kernel

theorem step170007 : Forces 14 118 15 [1,6,12,0,4,9,11,10,0,8,14,3,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step153272 : Forces 14 118 14 [1,6,12,0,4,9,11,10,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step170004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170005⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170006⟩, True.intro⟩, step170007⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118860 : Forces 14 118 13 [1,6,12,0,4,9,11,10,0,8,0,3,2] [] Required := by
  refine advance 4 6 ?_ step153272
  decide +kernel

theorem step118861 : Forces 14 118 13 [1,6,0,12,4,9,11,10,0,8,0,3,2] [] Required := by
  refine priced 68 [(5,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e2c418820c2),(1,p 0x1b356a2a4a5024318818c2)] ?_
  decide +kernel

theorem step118862 : Forces 14 118 13 [1,6,0,0,4,9,11,10,12,8,0,3,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step118863 : Forces 14 118 13 [1,6,0,0,4,9,11,10,0,8,12,3,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step71919 : Forces 14 118 12 [1,6,0,0,4,9,11,10,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step118859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118860⟩, step118861⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118862⟩, True.intro⟩, step118863⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71920 : Forces 14 118 12 [1,6,0,0,4,9,0,10,11,8,0,3,2] [] Required := by
  refine priced 10003 [(741,p 0x366ad435691ab41528e612728f34618830c2),(185,p 0xd9ab5111ce60e728b1c318818c2),(370,p 0x739c18c6)] ?_
  decide +kernel

theorem step71921 : Forces 14 118 12 [1,6,0,0,4,9,0,10,0,8,11,3,2] [] Required := by
  refine priced 10002 [(435,p 0xd9a941524e612728f34618830c2),(869,p 0xa9294111ce60e728d24318818c2),(435,p 0xa9294111ce60e728b1c318818c2)] ?_
  decide +kernel

theorem step38029 : Forces 14 118 11 [1,6,0,0,4,9,0,10,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step71916 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71917⟩, step71918⟩, True.intro⟩, True.intro⟩, step71919⟩, True.intro⟩, step71920⟩, True.intro⟩, step71921⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71922 : Forces 14 118 12 [1,6,0,0,4,9,0,0,10,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25d524e610728f34518828c2),(2,p 0x366ad455320e60e728d24418820c2),(2,p 0x356b2688e73091c318818c2)] ?_
  decide +kernel

theorem step71923 : Forces 14 118 12 [1,6,11,0,4,9,0,0,10,8,0,3,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step71924 : Forces 14 118 12 [1,6,0,11,4,9,0,0,10,8,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step118864 : Forces 14 118 13 [1,6,0,0,4,9,11,0,10,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step118865 : Forces 14 118 13 [1,6,12,0,4,9,11,0,10,8,0,3,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step118866 : Forces 14 118 13 [1,6,0,12,4,9,11,0,10,8,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step118867 : Forces 14 118 13 [1,6,0,0,4,9,11,12,10,8,0,3,2] [] Required := by
  refine priced 9998 [(417,p 0x366ad435691ab40f34618830c2),(416,p 0x366ad435691ab40f34518828c2),(834,p 0x18c6)] ?_
  decide +kernel

theorem step118868 : Forces 14 118 13 [1,6,0,0,4,9,11,0,10,8,12,3,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step71925 : Forces 14 118 12 [1,6,0,0,4,9,11,0,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step118864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118865⟩, step118866⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118867⟩, True.intro⟩, True.intro⟩, step118868⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71926 : Forces 14 118 12 [1,6,0,0,4,9,0,11,10,8,0,3,2] [] Required := by
  refine priced 10003 [(741,p 0x366ad435691ab41528e612728f34618830c2),(185,p 0xd9ab5111ce60e728b1c318818c2),(370,p 0x739c18c6)] ?_
  decide +kernel

theorem step71927 : Forces 14 118 12 [1,6,0,0,4,9,0,0,10,8,11,3,2] [] Required := by
  refine priced 58 [(4,p 0x5d524e610728f34518828c2),(2,p 0x55320e60e728d24418820c2),(2,p 0x2688e73091c318818c2)] ?_
  decide +kernel

theorem step38030 : Forces 14 118 11 [1,6,0,0,4,9,0,0,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step71922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71923⟩, step71924⟩, True.intro⟩, True.intro⟩, step71925⟩, step71926⟩, True.intro⟩, True.intro⟩, step71927⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38031 : Forces 14 118 11 [1,6,0,0,4,9,0,0,0,8,10,3,2] [] Required := by
  refine collision 4 6 10 12 13 ?_
  decide +kernel

theorem step20430 : Forces 14 118 10 [1,6,0,0,4,9,0,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step38025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38026⟩, step38027⟩, True.intro⟩, True.intro⟩, step38028⟩, step38029⟩, step38030⟩, True.intro⟩, step38031⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38032 : Forces 14 118 11 [1,6,0,0,4,0,9,0,0,8,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c990628f34518828c2),(2,p 0xd9ab51554941c88e628d24418820c2),(2,p 0x1ab5934c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step71928 : Forces 14 118 12 [1,6,10,0,4,0,9,0,0,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step71929 : Forces 14 118 12 [1,6,10,11,4,0,9,0,0,8,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c99062873103186),(2,p 0x6cd5a8aaa4a0e4473143188),(2,p 0x6ad64d321071e318a)] ?_
  decide +kernel

theorem step118869 : Forces 14 118 13 [1,6,10,0,4,11,9,0,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step118870 : Forces 14 118 13 [1,6,10,12,4,11,9,0,0,8,0,3,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step153273 : Forces 14 118 14 [1,6,10,0,4,11,9,12,0,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step153274 : Forces 14 118 14 [1,6,10,13,4,11,9,12,0,8,0,3,2] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step153275 : Forces 14 118 14 [1,6,10,0,4,11,9,12,13,8,0,3,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step153276 : Forces 14 118 14 [1,6,10,0,4,11,9,12,0,8,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step118871 : Forces 14 118 13 [1,6,10,0,4,11,9,12,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step153273 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153274⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153275⟩, True.intro⟩, step153276⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118872 : Forces 14 118 13 [1,6,10,0,4,11,9,0,12,8,0,3,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step118873 : Forces 14 118 13 [1,6,10,0,4,11,9,0,0,8,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step71930 : Forces 14 118 12 [1,6,10,0,4,11,9,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step118869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118870⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118871⟩, step118872⟩, True.intro⟩, step118873⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118874 : Forces 14 118 13 [1,6,10,0,4,0,9,11,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step118875 : Forces 14 118 13 [1,6,10,12,4,0,9,11,0,8,0,3,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step118876 : Forces 14 118 13 [1,6,10,0,4,12,9,11,0,8,0,3,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step118877 : Forces 14 118 13 [1,6,10,0,4,0,9,11,12,8,0,3,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step118878 : Forces 14 118 13 [1,6,10,0,4,0,9,11,0,8,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step71931 : Forces 14 118 12 [1,6,10,0,4,0,9,11,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step118874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118875⟩, True.intro⟩, step118876⟩, True.intro⟩, True.intro⟩, step118877⟩, True.intro⟩, step118878⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118879 : Forces 14 118 13 [1,6,10,0,4,0,9,0,11,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step118880 : Forces 14 118 13 [1,6,10,12,4,0,9,0,11,8,0,3,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step118881 : Forces 14 118 13 [1,6,10,0,4,12,9,0,11,8,0,3,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step153277 : Forces 14 118 14 [1,6,10,0,4,0,9,12,11,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step153278 : Forces 14 118 14 [1,6,10,13,4,0,9,12,11,8,0,3,2] [] Required := by
  refine collision 2 4 7 9 23 ?_
  decide +kernel

theorem step153279 : Forces 14 118 14 [1,6,10,0,4,13,9,12,11,8,0,3,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step153280 : Forces 14 118 14 [1,6,10,0,4,0,9,12,11,8,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step118882 : Forces 14 118 13 [1,6,10,0,4,0,9,12,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step153277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153278⟩, True.intro⟩, step153279⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153280⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118883 : Forces 14 118 13 [1,6,10,0,4,0,9,0,11,8,12,3,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step71932 : Forces 14 118 12 [1,6,10,0,4,0,9,0,11,8,0,3,2] [] Required := by
  refine splitGap ?_ step118879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118880⟩, True.intro⟩, step118881⟩, True.intro⟩, step118882⟩, True.intro⟩, True.intro⟩, step118883⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71933 : Forces 14 118 12 [1,6,10,0,4,0,9,0,0,8,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step38033 : Forces 14 118 11 [1,6,10,0,4,0,9,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step71928 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step71929⟩, True.intro⟩, step71930⟩, True.intro⟩, step71931⟩, step71932⟩, True.intro⟩, step71933⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38034 : Forces 14 118 11 [1,6,0,10,4,0,9,0,0,8,0,3,2] [] Required := by
  refine priced 20 [(1,p 0x6cd5a8dae520e4c8314418834518828c2),(1,p 0x6cd5a8daa520e448314398834518828c2)] ?_
  decide +kernel

theorem step71934 : Forces 14 118 12 [1,6,0,0,4,10,9,0,0,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step118884 : Forces 14 118 13 [1,6,11,0,4,10,9,0,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46d7290712830841478c41852082902),(2,p 0x1b356a2aa92838841868841842082102),(2,p 0x1ab5934c841c2108)] ?_
  decide +kernel

theorem step118885 : Forces 14 118 13 [1,6,11,12,4,10,9,0,0,8,0,3,2] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step153281 : Forces 14 118 14 [1,6,11,0,4,10,9,12,0,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step153282 : Forces 14 118 14 [1,6,11,13,4,10,9,12,0,8,0,3,2] [] Required := by
  refine collision 0 4 5 8 31 ?_
  decide +kernel

theorem step153283 : Forces 14 118 14 [1,6,11,0,4,10,9,12,13,8,0,3,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step153284 : Forces 14 118 14 [1,6,11,0,4,10,9,12,0,8,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step118886 : Forces 14 118 13 [1,6,11,0,4,10,9,12,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step153281 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153282⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153283⟩, True.intro⟩, step153284⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153285 : Forces 14 118 14 [1,6,11,0,4,10,9,0,12,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step153286 : Forces 14 118 14 [1,6,11,13,4,10,9,0,12,8,0,3,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step178776 : Forces 14 118 16 [1,6,11,0,4,10,9,13,12,8,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step178777 : Forces 14 118 16 [1,6,11,15,4,10,9,13,12,8,0,3,2] [] Required := by
  refine collision 0 4 7 10 33 ?_
  decide +kernel

theorem step178778 : Forces 14 118 16 [1,6,11,0,4,10,9,13,12,8,15,3,2] [] Required := by
  refine collision 8 10 10 13 20 ?_
  decide +kernel

theorem step170008 : Forces 14 118 15 [1,6,11,0,4,10,9,13,12,8,0,3,2] [] Required := by
  refine splitGap ?_ step178776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step178777⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178778⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153287 : Forces 14 118 14 [1,6,11,0,4,10,9,13,12,8,0,3,2] [] Required := by
  refine advance 4 6 ?_ step170008
  decide +kernel

theorem step153288 : Forces 14 118 14 [1,6,11,0,4,10,9,0,12,8,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step118887 : Forces 14 118 13 [1,6,11,0,4,10,9,0,12,8,0,3,2] [] Required := by
  refine splitGap ?_ step153285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153286⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153287⟩, True.intro⟩, True.intro⟩, step153288⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118888 : Forces 14 118 13 [1,6,11,0,4,10,9,0,0,8,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step71935 : Forces 14 118 12 [1,6,11,0,4,10,9,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step118884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118885⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118886⟩, step118887⟩, True.intro⟩, step118888⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71936 : Forces 14 118 12 [1,6,0,11,4,10,9,0,0,8,0,3,2] [] Required := by
  refine priced 10000 [(885,p 0x366ad46d52907128308414420834518828c2),(88,p 0xd9ab51954941c420c2c418820c2),(89,p 0xd9ab5154c841c420c24418820c2),(265,p 0x356b264210)] ?_
  decide +kernel

theorem step118889 : Forces 14 118 13 [1,6,0,0,4,10,9,11,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step118890 : Forces 14 118 13 [1,6,12,0,4,10,9,11,0,8,0,3,2] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step118891 : Forces 14 118 13 [1,6,0,12,4,10,9,11,0,8,0,3,2] [] Required := by
  refine priced 68 [(5,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e2c418820c2),(1,p 0x1b356a2a4a5024318818c2)] ?_
  decide +kernel

theorem step118892 : Forces 14 118 13 [1,6,0,0,4,10,9,11,12,8,0,3,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step118893 : Forces 14 118 13 [1,6,0,0,4,10,9,11,0,8,12,3,2] [] Required := by
  refine collision 4 7 9 12 23 ?_
  decide +kernel

theorem step71937 : Forces 14 118 12 [1,6,0,0,4,10,9,11,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step118889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118890⟩, step118891⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118892⟩, True.intro⟩, step118893⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71938 : Forces 14 118 12 [1,6,0,0,4,10,9,0,11,8,0,3,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step71939 : Forces 14 118 12 [1,6,0,0,4,10,9,0,0,8,11,3,2] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step38035 : Forces 14 118 11 [1,6,0,0,4,10,9,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step71934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71935⟩, step71936⟩, True.intro⟩, True.intro⟩, True.intro⟩, step71937⟩, step71938⟩, True.intro⟩, step71939⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71940 : Forces 14 118 12 [1,6,0,0,4,0,9,10,0,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step118894 : Forces 14 118 13 [1,6,11,0,4,0,9,10,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step118895 : Forces 14 118 13 [1,6,11,12,4,0,9,10,0,8,0,3,2] [] Required := by
  refine priced 10003 [(31,p 0x6cd5a8d96940a49ca9062873103186),(550,p 0x6cd5a8d96940a49c99062873103186),(31,p 0x366ad46ca4a0524e4c83143188),(168,p 0x366ad464a4a04a4e4473143188),(321,p 0x366ad454a4a04a4e4473143188),(107,p 0xd9ab515292822398a),(31,p 0xa4a4398c),(382,p 0x318c)] ?_
  decide +kernel

theorem step153289 : Forces 14 118 14 [1,6,11,0,4,12,9,10,0,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814938949878c41852082902),(2,p 0x6cd5a8a94940949c68841842082102),(2,p 0x6ad64c94a02108)] ?_
  decide +kernel

theorem step153290 : Forces 14 118 14 [1,6,11,13,4,12,9,10,0,8,0,3,2] [] Required := by
  refine collision 0 4 5 8 31 ?_
  decide +kernel

theorem step153291 : Forces 14 118 14 [1,6,11,0,4,12,9,10,13,8,0,3,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step153292 : Forces 14 118 14 [1,6,11,0,4,12,9,10,0,8,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step118896 : Forces 14 118 13 [1,6,11,0,4,12,9,10,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step153289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153290⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153291⟩, True.intro⟩, step153292⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153293 : Forces 14 118 14 [1,6,11,0,4,0,9,10,12,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step153294 : Forces 14 118 14 [1,6,11,13,4,0,9,10,12,8,0,3,2] [] Required := by
  refine collision 1 4 7 10 30 ?_
  decide +kernel

theorem step153295 : Forces 14 118 14 [1,6,11,0,4,13,9,10,12,8,0,3,2] [] Required := by
  refine collision 5 7 7 9 22 ?_
  decide +kernel

theorem step153296 : Forces 14 118 14 [1,6,11,0,4,0,9,10,12,8,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step118897 : Forces 14 118 13 [1,6,11,0,4,0,9,10,12,8,0,3,2] [] Required := by
  refine splitGap ?_ step153293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153294⟩, True.intro⟩, step153295⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153296⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118898 : Forces 14 118 13 [1,6,11,0,4,0,9,10,0,8,12,3,2] [] Required := by
  refine collision 1 3 10 13 17 ?_
  decide +kernel

theorem step71941 : Forces 14 118 12 [1,6,11,0,4,0,9,10,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step118894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step118895⟩, True.intro⟩, step118896⟩, True.intro⟩, True.intro⟩, step118897⟩, True.intro⟩, step118898⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71942 : Forces 14 118 12 [1,6,0,11,4,0,9,10,0,8,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x366ad46ca4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step118899 : Forces 14 118 13 [1,6,0,0,4,11,9,10,0,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step118900 : Forces 14 118 13 [1,6,12,0,4,11,9,10,0,8,0,3,2] [] Required := by
  refine collision 0 3 6 8 19 ?_
  decide +kernel

theorem step118901 : Forces 14 118 13 [1,6,0,12,4,11,9,10,0,8,0,3,2] [] Required := by
  refine priced 68 [(5,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e2c418820c2),(1,p 0x1b356a2a4a5024318818c2)] ?_
  decide +kernel

theorem step118902 : Forces 14 118 13 [1,6,0,0,4,11,9,10,12,8,0,3,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step118903 : Forces 14 118 13 [1,6,0,0,4,11,9,10,0,8,12,3,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step71943 : Forces 14 118 12 [1,6,0,0,4,11,9,10,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step118899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118900⟩, step118901⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118902⟩, True.intro⟩, step118903⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71944 : Forces 14 118 12 [1,6,0,0,4,0,9,10,11,8,0,3,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step71945 : Forces 14 118 12 [1,6,0,0,4,0,9,10,0,8,11,3,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step38036 : Forces 14 118 11 [1,6,0,0,4,0,9,10,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step71940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71941⟩, step71942⟩, True.intro⟩, step71943⟩, True.intro⟩, True.intro⟩, step71944⟩, True.intro⟩, step71945⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71946 : Forces 14 118 12 [1,6,0,0,4,0,9,0,10,8,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a86ad25ca41c990628f34518828c2),(2,p 0x366ad454941c88e628d24418820c2),(2,p 0x6ad64c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step71947 : Forces 14 118 12 [1,6,11,0,4,0,9,0,10,8,0,3,2] [] Required := by
  refine collision 0 3 8 10 18 ?_
  decide +kernel

theorem step71948 : Forces 14 118 12 [1,6,0,11,4,0,9,0,10,8,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x366ad435692e520e4c8314398834518828c2)] ?_
  decide +kernel

theorem step118904 : Forces 14 118 13 [1,6,0,0,4,11,9,0,10,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step118905 : Forces 14 118 13 [1,6,12,0,4,11,9,0,10,8,0,3,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step118906 : Forces 14 118 13 [1,6,0,12,4,11,9,0,10,8,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a4b948389418420a34518828c2)] ?_
  decide +kernel

theorem step153297 : Forces 14 118 14 [1,6,0,0,4,11,9,12,10,8,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step153298 : Forces 14 118 14 [1,6,13,0,4,11,9,12,10,8,0,3,2] [] Required := by
  refine collision 0 3 5 7 20 ?_
  decide +kernel

theorem step153299 : Forces 14 118 14 [1,6,0,13,4,11,9,12,10,8,0,3,2] [] Required := by
  refine priced 40 [(1,p 0xd9ab50d5a45ad034618830c2),(2,p 0x6cd5a86ad234518828c2),(2,p 0x366ad424318818c2)] ?_
  decide +kernel

theorem step153300 : Forces 14 118 14 [1,6,0,0,4,11,9,12,10,8,13,3,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step118907 : Forces 14 118 13 [1,6,0,0,4,11,9,12,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step153297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step153298⟩, step153299⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step153300⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118908 : Forces 14 118 13 [1,6,0,0,4,11,9,0,10,8,12,3,2] [] Required := by
  refine collision 4 6 10 12 15 ?_
  decide +kernel

theorem step71949 : Forces 14 118 12 [1,6,0,0,4,11,9,0,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step118904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118905⟩, step118906⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118907⟩, True.intro⟩, True.intro⟩, step118908⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step118909 : Forces 14 118 13 [1,6,0,0,4,0,9,11,10,8,0,3,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step118910 : Forces 14 118 13 [1,6,12,0,4,0,9,11,10,8,0,3,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step118911 : Forces 14 118 13 [1,6,0,12,4,0,9,11,10,8,0,3,2] [] Required := by
  refine priced 10 [(1,p 0xd9ab50d5a45ad04c8314398834518828c2)] ?_
  decide +kernel

theorem step118912 : Forces 14 118 13 [1,6,0,0,4,12,9,11,10,8,0,3,2] [] Required := by
  refine collision 5 7 7 9 21 ?_
  decide +kernel

theorem step118913 : Forces 14 118 13 [1,6,0,0,4,0,9,11,10,8,12,3,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step71950 : Forces 14 118 12 [1,6,0,0,4,0,9,11,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step118909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step118910⟩, step118911⟩, True.intro⟩, step118912⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step118913⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step71951 : Forces 14 118 12 [1,6,0,0,4,0,9,0,10,8,11,3,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step38037 : Forces 14 118 11 [1,6,0,0,4,0,9,0,10,8,0,3,2] [] Required := by
  refine splitGap ?_ step71946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step71947⟩, step71948⟩, True.intro⟩, step71949⟩, True.intro⟩, step71950⟩, True.intro⟩, True.intro⟩, step71951⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38038 : Forces 14 118 11 [1,6,0,0,4,0,9,0,0,8,10,3,2] [] Required := by
  refine priced 9998 [(526,p 0x1b5ca41c990628f2c518828c2),(263,p 0x1954941c890628f2c518828c2),(790,p 0x154c841c78e628b1c318818c2),(526,p 0x21081218c6)] ?_
  decide +kernel

theorem step20431 : Forces 14 118 10 [1,6,0,0,4,0,9,0,0,8,0,3,2] [] Required := by
  refine splitGap ?_ step38032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38033⟩, step38034⟩, True.intro⟩, step38035⟩, True.intro⟩, step38036⟩, step38037⟩, True.intro⟩, step38038⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
