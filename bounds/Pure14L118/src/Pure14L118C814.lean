import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step38450 : Forces 14 118 11 [1,6,0,8,0,4,0,0,0,0,9,3,2] [10] Required := by
  refine priced 58 [(4,p 0x6db5d524e622394834518828c2),(2,p 0x6d555320e61e314824418820c2),(2,p 0x154d3447398314a1c318818c2)] ?_
  decide +kernel

theorem step38451 : Forces 14 118 11 [1,6,10,8,0,4,0,0,0,0,9,3,2] [] Required := by
  refine priced 10001 [(833,p 0xdaaaa641cc3c62902946),(834,p 0x6d54d11ce61a3148),(833,p 0x154d3447398314a)] ?_
  decide +kernel

theorem step38452 : Forces 14 118 11 [1,6,0,8,10,4,0,0,0,0,9,3,2] [] Required := by
  refine collision 4 6 10 13 14 ?_
  decide +kernel

theorem step38453 : Forces 14 118 11 [1,6,0,8,0,4,10,0,0,0,9,3,2] [] Required := by
  refine collision 5 7 10 13 14 ?_
  decide +kernel

theorem step72909 : Forces 14 118 12 [1,6,0,8,0,4,0,10,0,0,9,3,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step72910 : Forces 14 118 12 [1,6,11,8,0,4,0,10,0,0,9,3,2] [] Required := by
  refine priced 10001 [(588,p 0x6d529282641cc3c62902946),(588,p 0x6d525282241cc3462902946),(589,p 0x36a92941120e61a3148),(588,p 0xaa64a50447398314a)] ?_
  decide +kernel

theorem step72911 : Forces 14 118 12 [1,6,0,8,11,4,0,10,0,0,9,3,2] [] Required := by
  refine priced 9998 [(769,p 0x1b6cb4a0992730839439c834618830c2),(769,p 0x2a4a523c739818c6),(1539,p 0x5494a439ce)] ?_
  decide +kernel

theorem step72912 : Forces 14 118 12 [1,6,0,8,0,4,11,10,0,0,9,3,2] [] Required := by
  refine priced 10000 [(526,p 0x1b6ca4a04a4e25262239482c418820c2),(1053,p 0xdaa4a5025271e314824418820c2),(526,p 0x94a4294a),(527,p 0x4a52)] ?_
  decide +kernel

theorem step153929 : Forces 14 118 14 [1,6,0,8,0,4,0,10,11,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step153930 : Forces 14 118 14 [1,6,13,8,0,4,0,10,11,0,9,3,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step153931 : Forces 14 118 14 [1,6,0,8,13,4,0,10,11,0,9,3,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step178957 : Forces 14 118 16 [1,6,0,8,0,4,13,10,11,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step178958 : Forces 14 118 16 [1,6,15,8,0,4,13,10,11,0,9,3,2] [] Required := by
  refine collision 1 3 7 9 21 ?_
  decide +kernel

theorem step178959 : Forces 14 118 16 [1,6,0,8,15,4,13,10,11,0,9,3,2] [] Required := by
  refine collision 3 5 6 8 23 ?_
  decide +kernel

theorem step178960 : Forces 14 118 16 [1,6,0,8,0,4,13,10,11,15,9,3,2] [] Required := by
  refine collision 5 8 9 12 27 ?_
  decide +kernel

theorem step170216 : Forces 14 118 15 [1,6,0,8,0,4,13,10,11,0,9,3,2] [] Required := by
  refine splitGap ?_ step178957 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178958⟩, True.intro⟩, step178959⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178960⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153932 : Forces 14 118 14 [1,6,0,8,0,4,13,10,11,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step170216
  decide +kernel

theorem step153933 : Forces 14 118 14 [1,6,0,8,0,4,0,10,11,13,9,3,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step120079 : Forces 14 118 13 [1,6,0,8,0,4,0,10,11,0,9,3,2] [] Required := by
  refine splitGap ?_ step153929 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step153930⟩, True.intro⟩, step153931⟩, True.intro⟩, step153932⟩, True.intro⟩, True.intro⟩, step153933⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72913 : Forces 14 118 12 [1,6,0,8,0,4,0,10,11,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step120079
  decide +kernel

theorem step72914 : Forces 14 118 12 [1,6,0,8,0,4,0,10,0,11,9,3,2] [] Required := by
  refine priced 10001 [(185,p 0xd9a941528e626414834618830c2),(371,p 0xd94941320e61e314824418820c2),(185,p 0xb94941120e61e314824418820c2),(1111,p 0xa92941120e61a314824318818c2)] ?_
  decide +kernel

theorem step38454 : Forces 14 118 11 [1,6,0,8,0,4,0,10,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step72909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72910⟩, True.intro⟩, step72911⟩, True.intro⟩, step72912⟩, True.intro⟩, step72913⟩, step72914⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72915 : Forces 14 118 12 [1,6,0,8,0,4,0,0,10,0,9,3,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step72916 : Forces 14 118 12 [1,6,11,8,0,4,0,0,10,0,9,3,2] [] Required := by
  refine priced 5 [(1,p 0x3252924d11ce61a2948),(1,p 0x52944cf1ce6162948)] ?_
  decide +kernel

theorem step72917 : Forces 14 118 12 [1,6,0,8,11,4,0,0,10,0,9,3,2] [] Required := by
  refine priced 11 [(1,p 0x1b35492a992730839439c834518828c2),(1,p 0x14a5113c739818c6),(1,p 0xa5284210)] ?_
  decide +kernel

theorem step72918 : Forces 14 118 12 [1,6,0,8,0,4,11,0,10,0,9,3,2] [] Required := by
  refine priced 1 [(1,p 0x294a10840529418c6)] ?_
  decide +kernel

theorem step153934 : Forces 14 118 14 [1,6,0,8,0,4,0,11,10,0,9,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step153935 : Forces 14 118 14 [1,6,13,8,0,4,0,11,10,0,9,3,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step153936 : Forces 14 118 14 [1,6,0,8,13,4,0,11,10,0,9,3,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step178961 : Forces 14 118 16 [1,6,0,8,0,4,13,11,10,0,9,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step178962 : Forces 14 118 16 [1,6,15,8,0,4,13,11,10,0,9,3,2] [] Required := by
  refine collision 1 3 7 9 21 ?_
  decide +kernel

theorem step184014 : Forces 14 118 17 [1,6,0,8,15,4,13,11,10,0,9,3,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step184015 : Forces 14 118 17 [1,6,16,8,15,4,13,11,10,0,9,3,2] [] Required := by
  refine collision 2 4 6 8 24 ?_
  decide +kernel

theorem step184016 : Forces 14 118 17 [1,6,0,8,15,4,13,11,10,16,9,3,2] [] Required := by
  refine collision 5 8 9 12 28 ?_
  decide +kernel

theorem step178963 : Forces 14 118 16 [1,6,0,8,15,4,13,11,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step184014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184015⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184016⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178964 : Forces 14 118 16 [1,6,0,8,0,4,13,11,10,15,9,3,2] [] Required := by
  refine collision 6 8 9 11 24 ?_
  decide +kernel

theorem step170217 : Forces 14 118 15 [1,6,0,8,0,4,13,11,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step178961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step178962⟩, True.intro⟩, step178963⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step178964⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153937 : Forces 14 118 14 [1,6,0,8,0,4,13,11,10,0,9,3,2] [] Required := by
  refine advance 10 13 ?_ step170217
  decide +kernel

theorem step153938 : Forces 14 118 14 [1,6,0,8,0,4,0,11,10,13,9,3,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step120080 : Forces 14 118 13 [1,6,0,8,0,4,0,11,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step153934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step153935⟩, True.intro⟩, step153936⟩, True.intro⟩, step153937⟩, True.intro⟩, True.intro⟩, step153938⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72919 : Forces 14 118 12 [1,6,0,8,0,4,0,11,10,0,9,3,2] [] Required := by
  refine advance 10 12 ?_ step120080
  decide +kernel

theorem step72920 : Forces 14 118 12 [1,6,0,8,0,4,0,0,10,11,9,3,2] [] Required := by
  refine priced 10001 [(19,p 0x6d524e62649483c618830c2),(651,p 0x5d524e622394834518828c2),(10,p 0x55324e61e39482c418820c2),(19,p 0x55324e61e314824418820c2),(340,p 0x55320e61e314824418820c2),(9,p 0x4d320e61e314824418820c2),(142,p 0x4d320e61a314824418820c2),(19,p 0x4d320e616294824418820c2),(113,p 0x2239ce)] ?_
  decide +kernel

theorem step38455 : Forces 14 118 11 [1,6,0,8,0,4,0,0,10,0,9,3,2] [] Required := by
  refine splitGap ?_ step72915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72916⟩, True.intro⟩, step72917⟩, True.intro⟩, step72918⟩, step72919⟩, True.intro⟩, step72920⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38456 : Forces 14 118 11 [1,6,0,8,0,4,0,0,0,10,9,3,2] [] Required := by
  refine priced 10000 [(385,p 0x1b55120e61e394824418820c2),(384,p 0x1b55120e61e314824418820c2),(385,p 0x174d120e61e314824418820c2),(769,p 0x154d11ce61a314824318818c2),(769,p 0x4d13c7398294a)] ?_
  decide +kernel

theorem step20712 : Forces 14 118 10 [1,6,0,8,0,4,0,0,0,0,9,3,2] [] Required := by
  refine splitGap ?_ step38450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38451⟩, True.intro⟩, step38452⟩, True.intro⟩, step38453⟩, step38454⟩, step38455⟩, step38456⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20713 : Forces 14 118 10 [1,6,0,0,8,4,0,0,0,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db5d524e610728f34518828c2),(2,p 0x1b6d555320e60e728d24418820c2),(2,p 0xdaa9a688e73091c318818c2)] ?_
  decide +kernel

theorem step38457 : Forces 14 118 11 [1,6,9,0,8,4,0,0,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6daea92730839478c41852082902),(2,p 0xdb6aaa990730739468841842082102),(2,p 0x6d54d34473982108)] ?_
  decide +kernel

theorem step38458 : Forces 14 118 11 [1,6,9,10,8,4,0,0,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0xdb6daea92730839439c8),(2,p 0x6db5554c839839ca),(2,p 0x36aa69a239cc)] ?_
  decide +kernel

theorem step38459 : Forces 14 118 11 [1,6,9,0,8,4,10,0,0,0,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x6db6d5290712830941478e41862083102),(1,p 0x1b55344841c2908),(4,p 0x2eaa64210)] ?_
  decide +kernel

theorem step72921 : Forces 14 118 12 [1,6,9,0,8,4,0,10,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839478c41852082902),(2,p 0x6db54a4a0990730739468841842082102),(2,p 0x36aa64a504473982108)] ?_
  decide +kernel

theorem step72922 : Forces 14 118 12 [1,6,9,11,8,4,0,10,0,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0a92730839439c8),(2,p 0x36daa52504c839839ca),(2,p 0x1b55325282239cc)] ?_
  decide +kernel

theorem step72923 : Forces 14 118 12 [1,6,9,0,8,4,11,10,0,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step153939 : Forces 14 118 14 [1,6,9,0,8,4,0,10,11,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839478c41852082902),(2,p 0x36d94a48a520990730739468841842082102),(2,p 0x3652944473982108)] ?_
  decide +kernel

theorem step153940 : Forces 14 118 14 [1,6,9,13,8,4,0,10,11,0,0,3,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step153941 : Forces 14 118 14 [1,6,9,0,8,4,13,10,11,0,0,3,2] [] Required := by
  refine priced 1 [(1,p 0x5ca5282108)] ?_
  decide +kernel

theorem step170218 : Forces 14 118 15 [1,6,9,0,8,4,0,10,11,13,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step170219 : Forces 14 118 15 [1,6,9,14,8,4,0,10,11,13,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839439c8),(2,p 0x366ad44c839839ca),(2,p 0x356b2239cc)] ?_
  decide +kernel

theorem step170220 : Forces 14 118 15 [1,6,9,0,8,4,14,10,11,13,0,3,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step170221 : Forces 14 118 15 [1,6,9,0,8,4,0,10,11,13,14,3,2] [] Required := by
  refine priced 9998 [(588,p 0x992730839478c41862083102),(2353,p 0x3c73982108)] ?_
  decide +kernel

theorem step153942 : Forces 14 118 14 [1,6,9,0,8,4,0,10,11,13,0,3,2] [] Required := by
  refine splitGap ?_ step170218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170219⟩, True.intro⟩, True.intro⟩, step170220⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170221⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153943 : Forces 14 118 14 [1,6,9,0,8,4,0,10,11,0,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step120081 : Forces 14 118 13 [1,6,9,0,8,4,0,10,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step153939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153940⟩, True.intro⟩, True.intro⟩, step153941⟩, True.intro⟩, True.intro⟩, step153942⟩, step153943⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72924 : Forces 14 118 12 [1,6,9,0,8,4,0,10,11,0,0,3,2] [] Required := by
  refine advance 4 6 ?_ step120081
  decide +kernel

theorem step153944 : Forces 14 118 14 [1,6,9,0,8,4,0,10,0,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step153945 : Forces 14 118 14 [1,6,9,13,8,4,0,10,0,11,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step153946 : Forces 14 118 14 [1,6,9,0,8,4,13,10,0,11,0,3,2] [] Required := by
  refine priced 1 [(1,p 0x16b5894a42108)] ?_
  decide +kernel

theorem step170222 : Forces 14 118 15 [1,6,9,0,8,4,0,10,13,11,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step170223 : Forces 14 118 15 [1,6,9,14,8,4,0,10,13,11,0,3,2] [] Required := by
  refine collision 2 4 7 9 23 ?_
  decide +kernel

theorem step170224 : Forces 14 118 15 [1,6,9,0,8,4,14,10,13,11,0,3,2] [] Required := by
  refine collision 6 8 8 10 24 ?_
  decide +kernel

theorem step170225 : Forces 14 118 15 [1,6,9,0,8,4,0,10,13,11,14,3,2] [] Required := by
  refine priced 9998 [(588,p 0x992730839478c41862083102),(2353,p 0x3c73982108)] ?_
  decide +kernel

theorem step153947 : Forces 14 118 14 [1,6,9,0,8,4,0,10,13,11,0,3,2] [] Required := by
  refine splitGap ?_ step170222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170223⟩, True.intro⟩, True.intro⟩, step170224⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170225⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153948 : Forces 14 118 14 [1,6,9,0,8,4,0,10,0,11,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step120082 : Forces 14 118 13 [1,6,9,0,8,4,0,10,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step153944 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153945⟩, True.intro⟩, True.intro⟩, step153946⟩, True.intro⟩, step153947⟩, True.intro⟩, step153948⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72925 : Forces 14 118 12 [1,6,9,0,8,4,0,10,0,11,0,3,2] [] Required := by
  refine advance 4 6 ?_ step120082
  decide +kernel

theorem step72926 : Forces 14 118 12 [1,6,9,0,8,4,0,10,0,0,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step38460 : Forces 14 118 11 [1,6,9,0,8,4,0,10,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step72921 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72922⟩, True.intro⟩, True.intro⟩, step72923⟩, True.intro⟩, step72924⟩, step72925⟩, step72926⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72927 : Forces 14 118 12 [1,6,9,0,8,4,0,0,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492ea92730839478c41852082902),(2,p 0x6db29492a990730739468841842082102),(2,p 0xd94a5134473982108)] ?_
  decide +kernel

theorem step72928 : Forces 14 118 12 [1,6,9,11,8,4,0,0,10,0,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6db35492ea92730839439c8),(2,p 0x36d94a4954c839839ca),(2,p 0x6ca5289a239cc)] ?_
  decide +kernel

theorem step72929 : Forces 14 118 12 [1,6,9,0,8,4,11,0,10,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step153949 : Forces 14 118 14 [1,6,9,0,8,4,0,11,10,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520a92730839478c41852082902),(2,p 0x36d94a48a520990730739468841842082102),(2,p 0x3652944473982108)] ?_
  decide +kernel

theorem step153950 : Forces 14 118 14 [1,6,9,13,8,4,0,11,10,0,0,3,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step153951 : Forces 14 118 14 [1,6,9,0,8,4,13,11,10,0,0,3,2] [] Required := by
  refine priced 1 [(1,p 0x5ca5282108)] ?_
  decide +kernel

theorem step170226 : Forces 14 118 15 [1,6,9,0,8,4,0,11,10,13,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step170227 : Forces 14 118 15 [1,6,9,14,8,4,0,11,10,13,0,3,2] [] Required := by
  refine collision 2 4 8 10 23 ?_
  decide +kernel

theorem step186017 : Forces 14 118 18 [1,6,9,0,8,4,14,11,10,13,0,3,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186018 : Forces 14 118 18 [1,6,9,17,8,4,14,11,10,13,0,3,2] [] Required := by
  refine collision 2 5 7 10 34 ?_
  decide +kernel

theorem step186019 : Forces 14 118 18 [1,6,9,0,8,4,14,11,10,13,17,3,2] [] Required := by
  refine collision 6 9 9 13 35 ?_
  decide +kernel

theorem step184017 : Forces 14 118 17 [1,6,9,0,8,4,14,11,10,13,0,3,2] [] Required := by
  refine splitGap ?_ step186017 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186018⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186019⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178965 : Forces 14 118 16 [1,6,9,0,8,4,14,11,10,13,0,3,2] [] Required := by
  refine advance 0 3 ?_ step184017
  decide +kernel

theorem step170228 : Forces 14 118 15 [1,6,9,0,8,4,14,11,10,13,0,3,2] [] Required := by
  refine advance 1 3 ?_ step178965
  decide +kernel

theorem step170229 : Forces 14 118 15 [1,6,9,0,8,4,0,11,10,13,14,3,2] [] Required := by
  refine priced 9998 [(588,p 0x992730839478c41862083102),(2353,p 0x3c73982108)] ?_
  decide +kernel

theorem step153952 : Forces 14 118 14 [1,6,9,0,8,4,0,11,10,13,0,3,2] [] Required := by
  refine splitGap ?_ step170226 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170227⟩, True.intro⟩, True.intro⟩, step170228⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170229⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153953 : Forces 14 118 14 [1,6,9,0,8,4,0,11,10,0,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step120083 : Forces 14 118 13 [1,6,9,0,8,4,0,11,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step153949 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153950⟩, True.intro⟩, True.intro⟩, step153951⟩, True.intro⟩, True.intro⟩, step153952⟩, step153953⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72930 : Forces 14 118 12 [1,6,9,0,8,4,0,11,10,0,0,3,2] [] Required := by
  refine advance 4 6 ?_ step120083
  decide +kernel

theorem step153954 : Forces 14 118 14 [1,6,9,0,8,4,0,0,10,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692ea92730839478c41852082902),(2,p 0x1b356a2a990730739468841842082102),(2,p 0x1ab5934473982108)] ?_
  decide +kernel

theorem step153955 : Forces 14 118 14 [1,6,9,13,8,4,0,0,10,11,0,3,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step153956 : Forces 14 118 14 [1,6,9,0,8,4,13,0,10,11,0,3,2] [] Required := by
  refine priced 5002 [(345,p 0x1b356a1ab497290712830941478c41862083102),(517,p 0x1ab5884202108)] ?_
  decide +kernel

theorem step170230 : Forces 14 118 15 [1,6,9,0,8,4,0,13,10,11,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step170231 : Forces 14 118 15 [1,6,9,14,8,4,0,13,10,11,0,3,2] [] Required := by
  refine collision 2 4 7 9 23 ?_
  decide +kernel

theorem step186020 : Forces 14 118 18 [1,6,9,0,8,4,14,13,10,11,0,3,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186021 : Forces 14 118 18 [1,6,9,17,8,4,14,13,10,11,0,3,2] [] Required := by
  refine collision 2 5 7 10 34 ?_
  decide +kernel

theorem step186022 : Forces 14 118 18 [1,6,9,0,8,4,14,13,10,11,17,3,2] [] Required := by
  refine collision 5 8 9 12 31 ?_
  decide +kernel

theorem step184018 : Forces 14 118 17 [1,6,9,0,8,4,14,13,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step186020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186021⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186022⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178966 : Forces 14 118 16 [1,6,9,0,8,4,14,13,10,11,0,3,2] [] Required := by
  refine advance 0 3 ?_ step184018
  decide +kernel

theorem step170232 : Forces 14 118 15 [1,6,9,0,8,4,14,13,10,11,0,3,2] [] Required := by
  refine advance 1 3 ?_ step178966
  decide +kernel

theorem step170233 : Forces 14 118 15 [1,6,9,0,8,4,0,13,10,11,14,3,2] [] Required := by
  refine priced 9998 [(588,p 0x992730839478c41862083102),(2353,p 0x3c73982108)] ?_
  decide +kernel

theorem step153957 : Forces 14 118 14 [1,6,9,0,8,4,0,13,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step170230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170231⟩, True.intro⟩, True.intro⟩, step170232⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170233⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153958 : Forces 14 118 14 [1,6,9,0,8,4,0,0,10,11,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step120084 : Forces 14 118 13 [1,6,9,0,8,4,0,0,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step153954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153955⟩, True.intro⟩, True.intro⟩, step153956⟩, step153957⟩, True.intro⟩, True.intro⟩, step153958⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72931 : Forces 14 118 12 [1,6,9,0,8,4,0,0,10,11,0,3,2] [] Required := by
  refine advance 4 6 ?_ step120084
  decide +kernel

theorem step72932 : Forces 14 118 12 [1,6,9,0,8,4,0,0,10,0,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step38461 : Forces 14 118 11 [1,6,9,0,8,4,0,0,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step72927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72928⟩, True.intro⟩, True.intro⟩, step72929⟩, step72930⟩, True.intro⟩, step72931⟩, step72932⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72933 : Forces 14 118 12 [1,6,9,0,8,4,0,0,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839478c41852082902),(2,p 0x6cd5a8aaa990730739468841842082102),(2,p 0x6ad64d34473982108)] ?_
  decide +kernel

theorem step72934 : Forces 14 118 12 [1,6,9,11,8,4,0,0,0,10,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x6cd5a8daea92730839439c8),(2,p 0x366ad45554c839839ca),(2,p 0x356b269a239cc)] ?_
  decide +kernel

theorem step72935 : Forces 14 118 12 [1,6,9,0,8,4,11,0,0,10,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step153959 : Forces 14 118 14 [1,6,9,0,8,4,0,11,0,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839478c41852082902),(2,p 0x366ad454a4a0990730739468841842082102),(2,p 0x356b264a504473982108)] ?_
  decide +kernel

theorem step153960 : Forces 14 118 14 [1,6,9,13,8,4,0,11,0,10,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0a92730839439c8),(2,p 0x1b356a2a52504c839839ca),(2,p 0x1ab59325282239cc)] ?_
  decide +kernel

theorem step153961 : Forces 14 118 14 [1,6,9,0,8,4,13,11,0,10,0,3,2] [] Required := by
  refine priced 1 [(1,p 0x16b5894a42108)] ?_
  decide +kernel

theorem step170234 : Forces 14 118 15 [1,6,9,0,8,4,0,11,13,10,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step170235 : Forces 14 118 15 [1,6,9,14,8,4,0,11,13,10,0,3,2] [] Required := by
  refine collision 2 4 8 10 23 ?_
  decide +kernel

theorem step186023 : Forces 14 118 18 [1,6,9,0,8,4,14,11,13,10,0,3,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186024 : Forces 14 118 18 [1,6,9,17,8,4,14,11,13,10,0,3,2] [] Required := by
  refine collision 2 5 7 10 34 ?_
  decide +kernel

theorem step186806 : Forces 14 118 20 [1,6,9,0,8,4,14,11,13,10,17,3,2] [19] Required := by
  refine priced 58 [(4,p 0x78c41852082902),(2,p 0x68841842082102),(2,p 0x2108)] ?_
  decide +kernel

theorem step186807 : Forces 14 118 20 [1,6,9,19,8,4,14,11,13,10,17,3,2] [] Required := by
  refine collision 3 5 9 11 27 ?_
  decide +kernel

theorem step186624 : Forces 14 118 19 [1,6,9,0,8,4,14,11,13,10,17,3,2] [] Required := by
  refine splitGap ?_ step186806 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186807⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step186025 : Forces 14 118 18 [1,6,9,0,8,4,14,11,13,10,17,3,2] [] Required := by
  refine advance 5 7 ?_ step186624
  decide +kernel

theorem step184019 : Forces 14 118 17 [1,6,9,0,8,4,14,11,13,10,0,3,2] [] Required := by
  refine splitGap ?_ step186023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186024⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186025⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178967 : Forces 14 118 16 [1,6,9,0,8,4,14,11,13,10,0,3,2] [] Required := by
  refine advance 0 3 ?_ step184019
  decide +kernel

theorem step170236 : Forces 14 118 15 [1,6,9,0,8,4,14,11,13,10,0,3,2] [] Required := by
  refine advance 1 3 ?_ step178967
  decide +kernel

theorem step170237 : Forces 14 118 15 [1,6,9,0,8,4,0,11,13,10,14,3,2] [] Required := by
  refine collision 7 9 9 11 24 ?_
  decide +kernel

theorem step153962 : Forces 14 118 14 [1,6,9,0,8,4,0,11,13,10,0,3,2] [] Required := by
  refine splitGap ?_ step170234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170235⟩, True.intro⟩, True.intro⟩, step170236⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170237⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153963 : Forces 14 118 14 [1,6,9,0,8,4,0,11,0,10,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step120085 : Forces 14 118 13 [1,6,9,0,8,4,0,11,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step153959 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153960⟩, True.intro⟩, True.intro⟩, step153961⟩, True.intro⟩, step153962⟩, True.intro⟩, step153963⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72936 : Forces 14 118 12 [1,6,9,0,8,4,0,11,0,10,0,3,2] [] Required := by
  refine advance 4 6 ?_ step120085
  decide +kernel

theorem step153964 : Forces 14 118 14 [1,6,9,0,8,4,0,0,11,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad435692ea92730839478c41852082902),(2,p 0x1b356a2a990730739468841842082102),(2,p 0x1ab5934473982108)] ?_
  decide +kernel

theorem step153965 : Forces 14 118 14 [1,6,9,13,8,4,0,0,11,10,0,3,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step153966 : Forces 14 118 14 [1,6,9,0,8,4,13,0,11,10,0,3,2] [] Required := by
  refine priced 1 [(1,p 0x16b5884202108)] ?_
  decide +kernel

theorem step170238 : Forces 14 118 15 [1,6,9,0,8,4,0,13,11,10,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839478c41852082902),(2,p 0x6cd5a8990730739468841842082102),(2,p 0x6ad64473982108)] ?_
  decide +kernel

theorem step170239 : Forces 14 118 15 [1,6,9,14,8,4,0,13,11,10,0,3,2] [] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0a92730839439c8),(2,p 0x366ad44c839839ca),(2,p 0x356b2239cc)] ?_
  decide +kernel

theorem step186026 : Forces 14 118 18 [1,6,9,0,8,4,14,13,11,10,0,3,2] [17] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step186027 : Forces 14 118 18 [1,6,9,17,8,4,14,13,11,10,0,3,2] [] Required := by
  refine collision 2 5 7 10 34 ?_
  decide +kernel

theorem step186028 : Forces 14 118 18 [1,6,9,0,8,4,14,13,11,10,17,3,2] [] Required := by
  refine collision 6 8 9 11 27 ?_
  decide +kernel

theorem step184020 : Forces 14 118 17 [1,6,9,0,8,4,14,13,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step186026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step186027⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step186028⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step178968 : Forces 14 118 16 [1,6,9,0,8,4,14,13,11,10,0,3,2] [] Required := by
  refine advance 0 3 ?_ step184020
  decide +kernel

theorem step170240 : Forces 14 118 15 [1,6,9,0,8,4,14,13,11,10,0,3,2] [] Required := by
  refine advance 1 3 ?_ step178968
  decide +kernel

theorem step170241 : Forces 14 118 15 [1,6,9,0,8,4,0,13,11,10,14,3,2] [] Required := by
  refine collision 7 9 9 11 24 ?_
  decide +kernel

theorem step153967 : Forces 14 118 14 [1,6,9,0,8,4,0,13,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step170238 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step170239⟩, True.intro⟩, True.intro⟩, step170240⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170241⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step153968 : Forces 14 118 14 [1,6,9,0,8,4,0,0,11,10,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step120086 : Forces 14 118 13 [1,6,9,0,8,4,0,0,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step153964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step153965⟩, True.intro⟩, True.intro⟩, step153966⟩, step153967⟩, True.intro⟩, True.intro⟩, step153968⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72937 : Forces 14 118 12 [1,6,9,0,8,4,0,0,11,10,0,3,2] [] Required := by
  refine advance 4 6 ?_ step120086
  decide +kernel

theorem step72938 : Forces 14 118 12 [1,6,9,0,8,4,0,0,0,10,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step38462 : Forces 14 118 11 [1,6,9,0,8,4,0,0,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step72933 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step72934⟩, True.intro⟩, True.intro⟩, step72935⟩, step72936⟩, step72937⟩, True.intro⟩, step72938⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38463 : Forces 14 118 11 [1,6,9,0,8,4,0,0,0,0,10,3,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step20714 : Forces 14 118 10 [1,6,9,0,8,4,0,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step38457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step38458⟩, True.intro⟩, True.intro⟩, step38459⟩, step38460⟩, step38461⟩, step38462⟩, step38463⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20715 : Forces 14 118 10 [1,6,0,9,8,4,0,0,0,0,0,3,2] [] Required := by
  refine priced 9997 [(208,p 0xdb6db6a92730939441c834618830c2),(417,p 0xdb6daea92730839441c834618830c2),(208,p 0xdb6dae992730839441c834618830c2),(417,p 0x36aa689e39cc)] ?_
  decide +kernel

theorem step38464 : Forces 14 118 11 [1,6,0,0,8,4,9,0,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e250610828f34518828c2),(2,p 0x6db555250710830d24418820c2),(2,p 0x36aa699083891c318818c2)] ?_
  decide +kernel

theorem step38465 : Forces 14 118 11 [1,6,10,0,8,4,9,0,0,0,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x6db6d5290712830941478e41862083102),(1,p 0x1b55344841c2908),(4,p 0x2eaa64210)] ?_
  decide +kernel

theorem step38466 : Forces 14 118 11 [1,6,0,10,8,4,9,0,0,0,0,3,2] [] Required := by
  refine priced 10002 [(877,p 0x6db6d52907128308414420834518828c2),(176,p 0x1b6d54c941c420c2c418820c2),(351,p 0x36aa64210)] ?_
  decide +kernel

theorem step38467 : Forces 14 118 11 [1,6,0,0,8,4,9,10,0,0,0,3,2] [] Required := by
  refine priced 10004 [(286,p 0x6db6cc4a0524e29261492913c718838c2),(1714,p 0xdaea92940d1c318818c2),(571,p 0x5494a418c6)] ?_
  decide +kernel

theorem step72939 : Forces 14 118 12 [1,6,0,0,8,4,9,0,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step72940 : Forces 14 118 12 [1,6,11,0,8,4,9,0,10,0,0,3,2] [] Required := by
  refine priced 9999 [(769,p 0x36d9aa495290712830941478c41862083102),(385,p 0x6ca5284210),(1923,p 0x5ca5284210)] ?_
  decide +kernel

theorem step72941 : Forces 14 118 12 [1,6,0,11,8,4,9,0,10,0,0,3,2] [] Required := by
  refine priced 10003 [(342,p 0x36d9aa49b29071483094144a083c618830c2),(513,p 0x1b6cd524a928389418420a34518828c2),(427,p 0xd94a50842018c6)] ?_
  decide +kernel

theorem step72942 : Forces 14 118 12 [1,6,0,0,8,4,9,11,10,0,0,3,2] [] Required := by
  refine collision 4 7 7 9 21 ?_
  decide +kernel

theorem step72943 : Forces 14 118 12 [1,6,0,0,8,4,9,0,10,11,0,3,2] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step72944 : Forces 14 118 12 [1,6,0,0,8,4,9,0,10,0,11,3,2] [] Required := by
  refine priced 4 [(1,p 0x5ca524990838b1c318818c2),(1,p 0x529421081618c6)] ?_
  decide +kernel

theorem step38468 : Forces 14 118 11 [1,6,0,0,8,4,9,0,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step72939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72940⟩, step72941⟩, True.intro⟩, True.intro⟩, True.intro⟩, step72942⟩, True.intro⟩, step72943⟩, step72944⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step72945 : Forces 14 118 12 [1,6,0,0,8,4,9,0,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step72946 : Forces 14 118 12 [1,6,11,0,8,4,9,0,0,10,0,3,2] [] Required := by
  refine priced 1 [(1,p 0x5ad64c84202108)] ?_
  decide +kernel

theorem step72947 : Forces 14 118 12 [1,6,0,11,8,4,9,0,0,10,0,3,2] [] Required := by
  refine priced 10000 [(400,p 0x366ad46d7290714830941442083c618830c2),(133,p 0x1b356a36a928389418420a34518828c2),(267,p 0x1b356a36a928389418420a2c418820c2),(400,p 0xd9ab5154c841c420c24318818c2)] ?_
  decide +kernel

theorem step72948 : Forces 14 118 12 [1,6,0,0,8,4,9,11,0,10,0,3,2] [] Required := by
  refine priced 9999 [(317,p 0x366ad46cd4a0524e29261492913c618830c2),(159,p 0x366ad46ca4a0524e252612928f34618830c2),(794,p 0x6cd5a8a92940d24318818c2),(793,p 0x94a418c6)] ?_
  decide +kernel

theorem step72949 : Forces 14 118 12 [1,6,0,0,8,4,9,0,11,10,0,3,2] [] Required := by
  refine collision 4 7 8 10 21 ?_
  decide +kernel

theorem step72950 : Forces 14 118 12 [1,6,0,0,8,4,9,0,0,10,11,3,2] [] Required := by
  refine collision 4 7 9 11 21 ?_
  decide +kernel

theorem step38469 : Forces 14 118 11 [1,6,0,0,8,4,9,0,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step72945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step72946⟩, step72947⟩, True.intro⟩, True.intro⟩, True.intro⟩, step72948⟩, step72949⟩, True.intro⟩, step72950⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38470 : Forces 14 118 11 [1,6,0,0,8,4,9,0,0,0,10,3,2] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step20716 : Forces 14 118 10 [1,6,0,0,8,4,9,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step38464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38465⟩, step38466⟩, True.intro⟩, True.intro⟩, True.intro⟩, step38467⟩, step38468⟩, step38469⟩, step38470⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
