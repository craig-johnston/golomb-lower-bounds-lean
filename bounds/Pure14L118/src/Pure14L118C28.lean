import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step5789 : Forces 14 118 9 [1,2,0,0,0,0,0,0,6,0,7,5,4] [8] Required := by
  refine priced 58 [(4,p 0xd9aa49755344f34518828c2),(2,p 0xd94a4954d13cd24418820c2),(2,p 0x14a51344f3491c318818c2)] ?_
  decide +kernel

theorem step5790 : Forces 14 118 9 [1,2,8,0,0,0,0,0,6,0,7,5,4] [] Required := by
  refine priced 1 [(1,p 0x294a1e6962108)] ?_
  decide +kernel

theorem step5791 : Forces 14 118 9 [1,2,0,8,0,0,0,0,6,0,7,5,4] [] Required := by
  refine priced 9997 [(714,p 0x6cd524ba69a239482c518828c2),(238,p 0x6cd524aa699e39482c518828c2),(238,p 0x5ca5249a679a294824418820c2),(715,p 0x89e318c),(238,p 0x8420318c)] ?_
  decide +kernel

theorem step5792 : Forces 14 118 9 [1,2,0,0,8,0,0,0,6,0,7,5,4] [] Required := by
  refine priced 9999 [(833,p 0x6cd524ba6990628f2c518828c2),(417,p 0x5ca5249a278c628b1c318818c2),(417,p 0xa5289a278c628b1c318818c2)] ?_
  decide +kernel

theorem step23255 : Forces 14 118 11 [1,2,0,0,0,8,0,0,6,0,7,5,4] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa49cc44f34518828c2),(2,p 0x6ca524aa641cc3cd24418820c2),(2,p 0xa5289a239cc3491c318818c2)] ?_
  decide +kernel

theorem step23256 : Forces 14 118 11 [1,2,10,0,0,8,0,0,6,0,7,5,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step43830 : Forces 14 118 12 [1,2,0,10,0,8,0,0,6,0,7,5,4] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step43831 : Forces 14 118 12 [1,2,11,10,0,8,0,0,6,0,7,5,4] [] Required := by
  refine priced 4 [(1,p 0x2e52924d11ce61a3148),(1,p 0xa5284210)] ?_
  decide +kernel

theorem step43832 : Forces 14 118 12 [1,2,0,10,11,8,0,0,6,0,7,5,4] [] Required := by
  refine priced 9 [(1,p 0x1b35492a992730739439c82c518828c2),(1,p 0x2239ce)] ?_
  decide +kernel

theorem step130879 : Forces 14 118 14 [1,2,0,10,0,8,11,0,6,0,7,5,4] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step130880 : Forces 14 118 14 [1,2,13,10,0,8,11,0,6,0,7,5,4] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step130881 : Forces 14 118 14 [1,2,0,10,13,8,11,0,6,0,7,5,4] [] Required := by
  refine priced 9 [(1,p 0x366a9254941c4a0c2c518828c2)] ?_
  decide +kernel

theorem step130882 : Forces 14 118 14 [1,2,0,10,0,8,11,13,6,0,7,5,4] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step130883 : Forces 14 118 14 [1,2,0,10,0,8,11,0,6,13,7,5,4] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step82835 : Forces 14 118 13 [1,2,0,10,0,8,11,0,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step130879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130880⟩, True.intro⟩, step130881⟩, True.intro⟩, True.intro⟩, step130882⟩, True.intro⟩, step130883⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43833 : Forces 14 118 12 [1,2,0,10,0,8,11,0,6,0,7,5,4] [] Required := by
  refine advance 10 12 ?_ step82835
  decide +kernel

theorem step130884 : Forces 14 118 14 [1,2,0,10,0,8,0,11,6,0,7,5,4] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step130885 : Forces 14 118 14 [1,2,13,10,0,8,0,11,6,0,7,5,4] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step159685 : Forces 14 118 15 [1,2,0,10,13,8,0,11,6,0,7,5,4] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step159686 : Forces 14 118 15 [1,2,14,10,13,8,0,11,6,0,7,5,4] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step159687 : Forces 14 118 15 [1,2,0,10,13,8,14,11,6,0,7,5,4] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step159688 : Forces 14 118 15 [1,2,0,10,13,8,0,11,6,14,7,5,4] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step130886 : Forces 14 118 14 [1,2,0,10,13,8,0,11,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step159685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159686⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159687⟩, True.intro⟩, True.intro⟩, step159688⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159689 : Forces 14 118 15 [1,2,0,10,0,8,13,11,6,0,7,5,4] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step159690 : Forces 14 118 15 [1,2,14,10,0,8,13,11,6,0,7,5,4] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step159691 : Forces 14 118 15 [1,2,0,10,14,8,13,11,6,0,7,5,4] [] Required := by
  refine collision 3 5 6 8 24 ?_
  decide +kernel

theorem step159692 : Forces 14 118 15 [1,2,0,10,0,8,13,11,6,14,7,5,4] [] Required := by
  refine collision 6 9 9 13 30 ?_
  decide +kernel

theorem step130887 : Forces 14 118 14 [1,2,0,10,0,8,13,11,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step159689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159690⟩, True.intro⟩, step159691⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159692⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130888 : Forces 14 118 14 [1,2,0,10,0,8,0,11,6,13,7,5,4] [] Required := by
  refine priced 58 [(4,p 0x1524e622394834518828c2),(2,p 0x1320e61e314824418820c2),(2,p 0x447398314a1c318818c2)] ?_
  decide +kernel

theorem step82836 : Forces 14 118 13 [1,2,0,10,0,8,0,11,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step130884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130885⟩, True.intro⟩, step130886⟩, True.intro⟩, step130887⟩, True.intro⟩, True.intro⟩, step130888⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43834 : Forces 14 118 12 [1,2,0,10,0,8,0,11,6,0,7,5,4] [] Required := by
  refine advance 10 12 ?_ step82836
  decide +kernel

theorem step43835 : Forces 14 118 12 [1,2,0,10,0,8,0,0,6,11,7,5,4] [] Required := by
  refine priced 58 [(4,p 0x5d524e622394834518828c2),(2,p 0x55320e61e314824418820c2),(2,p 0x13447398314a1c318818c2)] ?_
  decide +kernel

theorem step23257 : Forces 14 118 11 [1,2,0,10,0,8,0,0,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step43830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43831⟩, True.intro⟩, step43832⟩, True.intro⟩, step43833⟩, step43834⟩, True.intro⟩, step43835⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43836 : Forces 14 118 12 [1,2,0,0,10,8,0,0,6,0,7,5,4] [11] Required := by
  refine priced 58 [(4,p 0x366a925d524e610728f34518828c2),(2,p 0x36529255320e60e728d24418820c2),(2,p 0x294a2688e73091c318818c2)] ?_
  decide +kernel

theorem step43837 : Forces 14 118 12 [1,2,11,0,10,8,0,0,6,0,7,5,4] [] Required := by
  refine priced 2 [(1,p 0x5a9444739c2908),(1,p 0x2239ce)] ?_
  decide +kernel

theorem step43838 : Forces 14 118 12 [1,2,0,11,10,8,0,0,6,0,7,5,4] [] Required := by
  refine priced 21 [(1,p 0x1b354932a92730939441c834618830c2),(1,p 0x1b35492a992730839439c82c518828c2)] ?_
  decide +kernel

theorem step130889 : Forces 14 118 14 [1,2,0,0,10,8,11,0,6,0,7,5,4] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step130890 : Forces 14 118 14 [1,2,13,0,10,8,11,0,6,0,7,5,4] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step159693 : Forces 14 118 15 [1,2,0,13,10,8,11,0,6,0,7,5,4] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step159694 : Forces 14 118 15 [1,2,14,13,10,8,11,0,6,0,7,5,4] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step159695 : Forces 14 118 15 [1,2,0,13,10,8,11,14,6,0,7,5,4] [] Required := by
  refine collision 3 6 6 9 31 ?_
  decide +kernel

theorem step159696 : Forces 14 118 15 [1,2,0,13,10,8,11,0,6,14,7,5,4] [] Required := by
  refine priced 58 [(4,p 0xb948389418420a34518828c2),(2,p 0x54941c420c24418820c2),(2,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step130891 : Forces 14 118 14 [1,2,0,13,10,8,11,0,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step159693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159694⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159695⟩, True.intro⟩, step159696⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130892 : Forces 14 118 14 [1,2,0,0,10,8,11,13,6,0,7,5,4] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step130893 : Forces 14 118 14 [1,2,0,0,10,8,11,0,6,13,7,5,4] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step82837 : Forces 14 118 13 [1,2,0,0,10,8,11,0,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step130889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130890⟩, step130891⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130892⟩, True.intro⟩, step130893⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43839 : Forces 14 118 12 [1,2,0,0,10,8,11,0,6,0,7,5,4] [] Required := by
  refine advance 10 12 ?_ step82837
  decide +kernel

theorem step43840 : Forces 14 118 12 [1,2,0,0,10,8,0,11,6,0,7,5,4] [] Required := by
  refine priced 10003 [(741,p 0x1b35491aa41524e612728f34618830c2),(370,p 0xa52878e73091c318818c2),(1111,p 0x39ce)] ?_
  decide +kernel

theorem step43841 : Forces 14 118 12 [1,2,0,0,10,8,0,0,6,11,7,5,4] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step23258 : Forces 14 118 11 [1,2,0,0,10,8,0,0,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step43836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43837⟩, step43838⟩, True.intro⟩, True.intro⟩, step43839⟩, step43840⟩, True.intro⟩, step43841⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43842 : Forces 14 118 12 [1,2,0,0,0,8,10,0,6,0,7,5,4] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c4a0c44f34518828c2),(2,p 0x36529254941c420c3cd24418820c2),(2,p 0x294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step43843 : Forces 14 118 12 [1,2,11,0,0,8,10,0,6,0,7,5,4] [] Required := by
  refine priced 4 [(1,p 0xb94a49321071a2108),(1,p 0x52942108162108),(1,p 0x162108)] ?_
  decide +kernel

theorem step130894 : Forces 14 118 14 [1,2,0,11,0,8,10,0,6,0,7,5,4] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step130895 : Forces 14 118 14 [1,2,13,11,0,8,10,0,6,0,7,5,4] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step159697 : Forces 14 118 15 [1,2,0,11,13,8,10,0,6,0,7,5,4] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step159698 : Forces 14 118 15 [1,2,14,11,13,8,10,0,6,0,7,5,4] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step159699 : Forces 14 118 15 [1,2,0,11,13,8,10,14,6,0,7,5,4] [] Required := by
  refine collision 3 5 6 8 24 ?_
  decide +kernel

theorem step159700 : Forces 14 118 15 [1,2,0,11,13,8,10,0,6,14,7,5,4] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step130896 : Forces 14 118 14 [1,2,0,11,13,8,10,0,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step159697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159698⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159699⟩, True.intro⟩, step159700⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159701 : Forces 14 118 15 [1,2,0,11,0,8,10,13,6,0,7,5,4] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step159702 : Forces 14 118 15 [1,2,14,11,0,8,10,13,6,0,7,5,4] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step173287 : Forces 14 118 16 [1,2,0,11,14,8,10,13,6,0,7,5,4] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step173288 : Forces 14 118 16 [1,2,15,11,14,8,10,13,6,0,7,5,4] [] Required := by
  refine collision 0 4 6 9 29 ?_
  decide +kernel

theorem step173289 : Forces 14 118 16 [1,2,0,11,14,8,10,13,6,15,7,5,4] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step159703 : Forces 14 118 15 [1,2,0,11,14,8,10,13,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step173287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173288⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173289⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159704 : Forces 14 118 15 [1,2,0,11,0,8,10,13,6,14,7,5,4] [] Required := by
  refine priced 58 [(4,p 0x22394834518828c2),(2,p 0x1e314824418820c2),(2,p 0x314a1c318818c2)] ?_
  decide +kernel

theorem step130897 : Forces 14 118 14 [1,2,0,11,0,8,10,13,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step159701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159702⟩, True.intro⟩, step159703⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159704⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130898 : Forces 14 118 14 [1,2,0,11,0,8,10,0,6,13,7,5,4] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step82838 : Forces 14 118 13 [1,2,0,11,0,8,10,0,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step130894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130895⟩, True.intro⟩, step130896⟩, True.intro⟩, True.intro⟩, step130897⟩, True.intro⟩, step130898⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43844 : Forces 14 118 12 [1,2,0,11,0,8,10,0,6,0,7,5,4] [] Required := by
  refine advance 10 12 ?_ step82838
  decide +kernel

theorem step130899 : Forces 14 118 14 [1,2,0,0,11,8,10,0,6,0,7,5,4] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step130900 : Forces 14 118 14 [1,2,13,0,11,8,10,0,6,0,7,5,4] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step159705 : Forces 14 118 15 [1,2,0,13,11,8,10,0,6,0,7,5,4] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step159706 : Forces 14 118 15 [1,2,14,13,11,8,10,0,6,0,7,5,4] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step159707 : Forces 14 118 15 [1,2,0,13,11,8,10,14,6,0,7,5,4] [] Required := by
  refine collision 3 5 6 8 24 ?_
  decide +kernel

theorem step159708 : Forces 14 118 15 [1,2,0,13,11,8,10,0,6,14,7,5,4] [] Required := by
  refine collision 3 6 8 12 32 ?_
  decide +kernel

theorem step130901 : Forces 14 118 14 [1,2,0,13,11,8,10,0,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step159705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159706⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159707⟩, True.intro⟩, step159708⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130902 : Forces 14 118 14 [1,2,0,0,11,8,10,13,6,0,7,5,4] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step130903 : Forces 14 118 14 [1,2,0,0,11,8,10,0,6,13,7,5,4] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step82839 : Forces 14 118 13 [1,2,0,0,11,8,10,0,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step130899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130900⟩, step130901⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130902⟩, True.intro⟩, step130903⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43845 : Forces 14 118 12 [1,2,0,0,11,8,10,0,6,0,7,5,4] [] Required := by
  refine advance 10 12 ?_ step82839
  decide +kernel

theorem step43846 : Forces 14 118 12 [1,2,0,0,0,8,10,11,6,0,7,5,4] [] Required := by
  refine priced 9 [(1,p 0x6cc524529044d24418820c2),(1,p 0x52943491c318818c2),(1,p 0x162108)] ?_
  decide +kernel

theorem step43847 : Forces 14 118 12 [1,2,0,0,0,8,10,0,6,11,7,5,4] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step23259 : Forces 14 118 11 [1,2,0,0,0,8,10,0,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step43842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43843⟩, step43844⟩, step43845⟩, True.intro⟩, True.intro⟩, step43846⟩, True.intro⟩, step43847⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23260 : Forces 14 118 11 [1,2,0,0,0,8,0,10,6,0,7,5,4] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step23261 : Forces 14 118 11 [1,2,0,0,0,8,0,0,6,10,7,5,4] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step12472 : Forces 14 118 10 [1,2,0,0,0,8,0,0,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step23255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23256⟩, step23257⟩, step23258⟩, True.intro⟩, step23259⟩, step23260⟩, True.intro⟩, step23261⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5793 : Forces 14 118 9 [1,2,0,0,0,8,0,0,6,0,7,5,4] [] Required := by
  refine advance 11 13 ?_ step12472
  decide +kernel

theorem step23262 : Forces 14 118 11 [1,2,0,0,0,0,8,0,6,0,7,5,4] [10] Required := by
  refine priced 58 [(4,p 0x6cd524b94839344f34518828c2),(2,p 0x6ca524a9283913cd24418820c2),(2,p 0xa528990838f3491c318818c2)] ?_
  decide +kernel

theorem step23263 : Forces 14 118 11 [1,2,10,0,0,0,8,0,6,0,7,5,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step43848 : Forces 14 118 12 [1,2,0,10,0,0,8,0,6,0,7,5,4] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step43849 : Forces 14 118 12 [1,2,11,10,0,0,8,0,6,0,7,5,4] [] Required := by
  refine priced 10001 [(714,p 0x1b35492a520e4d11ca40a51852882942),(715,p 0x3252924c941c89e2948)] ?_
  decide +kernel

theorem step43850 : Forces 14 118 12 [1,2,0,10,11,0,8,0,6,0,7,5,4] [] Required := by
  refine priced 10000 [(333,p 0x1b35492e520e4c831439882c518828c2),(667,p 0x1b35492a4a0e4c831439882c518828c2),(333,p 0x52944c841c398c1c318818c2),(334,p 0x8420318c)] ?_
  decide +kernel

theorem step130904 : Forces 14 118 14 [1,2,0,10,0,11,8,0,6,0,7,5,4] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step130905 : Forces 14 118 14 [1,2,13,10,0,11,8,0,6,0,7,5,4] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step130906 : Forces 14 118 14 [1,2,0,10,13,11,8,0,6,0,7,5,4] [] Required := by
  refine priced 9 [(1,p 0x366a9254941c4a0c2c518828c2)] ?_
  decide +kernel

theorem step130907 : Forces 14 118 14 [1,2,0,10,0,11,8,13,6,0,7,5,4] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step130908 : Forces 14 118 14 [1,2,0,10,0,11,8,0,6,13,7,5,4] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step82840 : Forces 14 118 13 [1,2,0,10,0,11,8,0,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step130904 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130905⟩, True.intro⟩, step130906⟩, True.intro⟩, True.intro⟩, step130907⟩, True.intro⟩, step130908⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43851 : Forces 14 118 12 [1,2,0,10,0,11,8,0,6,0,7,5,4] [] Required := by
  refine advance 10 12 ?_ step82840
  decide +kernel

theorem step43852 : Forces 14 118 12 [1,2,0,10,0,0,8,11,6,0,7,5,4] [] Required := by
  refine priced 9999 [(833,p 0x1b354916a40a51c9a239482c518828c2),(834,p 0x294a1e294a1c318818c2),(833,p 0x1a294a)] ?_
  decide +kernel

theorem step43853 : Forces 14 118 12 [1,2,0,10,0,0,8,0,6,11,7,5,4] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step23264 : Forces 14 118 11 [1,2,0,10,0,0,8,0,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step43848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43849⟩, True.intro⟩, step43850⟩, step43851⟩, True.intro⟩, step43852⟩, True.intro⟩, step43853⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43854 : Forces 14 118 12 [1,2,0,0,10,0,8,0,6,0,7,5,4] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step43855 : Forces 14 118 12 [1,2,11,0,10,0,8,0,6,0,7,5,4] [] Required := by
  refine priced 9999 [(588,p 0x1b35492a4a0e44731468a41852082902),(294,p 0x1b2d49264a0e3c731458a41852082102),(294,p 0xd94a49321071e318a2c420c2104),(1471,p 0x294a26420e3c63142108)] ?_
  decide +kernel

theorem step43856 : Forces 14 118 12 [1,2,0,11,10,0,8,0,6,0,7,5,4] [] Required := by
  refine priced 10000 [(333,p 0x1b35492e520e4c831439882c518828c2),(667,p 0x1b35492a4a0e4c831439882c518828c2),(333,p 0x52944c841c398c1c318818c2),(334,p 0x8420318c)] ?_
  decide +kernel

theorem step130909 : Forces 14 118 14 [1,2,0,0,10,11,8,0,6,0,7,5,4] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step130910 : Forces 14 118 14 [1,2,13,0,10,11,8,0,6,0,7,5,4] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step159709 : Forces 14 118 15 [1,2,0,13,10,11,8,0,6,0,7,5,4] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step159710 : Forces 14 118 15 [1,2,14,13,10,11,8,0,6,0,7,5,4] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step173290 : Forces 14 118 16 [1,2,0,13,10,11,8,14,6,0,7,5,4] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step173291 : Forces 14 118 16 [1,2,15,13,10,11,8,14,6,0,7,5,4] [] Required := by
  refine collision 2 4 6 9 28 ?_
  decide +kernel

theorem step173292 : Forces 14 118 16 [1,2,0,13,10,11,8,14,6,15,7,5,4] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step159711 : Forces 14 118 15 [1,2,0,13,10,11,8,14,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step173290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173291⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173292⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159712 : Forces 14 118 15 [1,2,0,13,10,11,8,0,6,14,7,5,4] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step130911 : Forces 14 118 14 [1,2,0,13,10,11,8,0,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step159709 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159710⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159711⟩, True.intro⟩, step159712⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130912 : Forces 14 118 14 [1,2,0,0,10,11,8,13,6,0,7,5,4] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step130913 : Forces 14 118 14 [1,2,0,0,10,11,8,0,6,13,7,5,4] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step82841 : Forces 14 118 13 [1,2,0,0,10,11,8,0,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step130909 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130910⟩, step130911⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130912⟩, True.intro⟩, step130913⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43857 : Forces 14 118 12 [1,2,0,0,10,11,8,0,6,0,7,5,4] [] Required := by
  refine advance 10 12 ?_ step82841
  decide +kernel

theorem step43858 : Forces 14 118 12 [1,2,0,0,10,0,8,11,6,0,7,5,4] [] Required := by
  refine priced 9999 [(833,p 0x1b354916a40a51c990628f2c518828c2),(834,p 0x294a0e63091c318818c2),(833,p 0x63182108)] ?_
  decide +kernel

theorem step43859 : Forces 14 118 12 [1,2,0,0,10,0,8,0,6,11,7,5,4] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step23265 : Forces 14 118 11 [1,2,0,0,10,0,8,0,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step43854 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43855⟩, step43856⟩, True.intro⟩, step43857⟩, True.intro⟩, step43858⟩, True.intro⟩, step43859⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43860 : Forces 14 118 12 [1,2,0,0,0,10,8,0,6,0,7,5,4] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c4a0c44f34518828c2),(2,p 0x36529254941c420c3cd24418820c2),(2,p 0x294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step43861 : Forces 14 118 12 [1,2,11,0,0,10,8,0,6,0,7,5,4] [] Required := by
  refine priced 4 [(1,p 0xb94a49321071a2108),(1,p 0x52942108162108),(1,p 0x162108)] ?_
  decide +kernel

theorem step130914 : Forces 14 118 14 [1,2,0,11,0,10,8,0,6,0,7,5,4] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step130915 : Forces 14 118 14 [1,2,13,11,0,10,8,0,6,0,7,5,4] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step159713 : Forces 14 118 15 [1,2,0,11,13,10,8,0,6,0,7,5,4] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step159714 : Forces 14 118 15 [1,2,14,11,13,10,8,0,6,0,7,5,4] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step173293 : Forces 14 118 16 [1,2,0,11,13,10,8,14,6,0,7,5,4] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step173294 : Forces 14 118 16 [1,2,15,11,13,10,8,14,6,0,7,5,4] [] Required := by
  refine collision 1 4 6 9 28 ?_
  decide +kernel

theorem step173295 : Forces 14 118 16 [1,2,0,11,13,10,8,14,6,15,7,5,4] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step159715 : Forces 14 118 15 [1,2,0,11,13,10,8,14,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step173293 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173294⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173295⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159716 : Forces 14 118 15 [1,2,0,11,13,10,8,0,6,14,7,5,4] [] Required := by
  refine priced 58 [(4,p 0xb948389418420a34518828c2),(2,p 0x54941c420c24418820c2),(2,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step130916 : Forces 14 118 14 [1,2,0,11,13,10,8,0,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step159713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159714⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159715⟩, True.intro⟩, step159716⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130917 : Forces 14 118 14 [1,2,0,11,0,10,8,13,6,0,7,5,4] [] Required := by
  refine priced 10000 [(1111,p 0x36629229481e314824418820c2),(1111,p 0xa528294a1c318818c2),(3334,p 0x294a)] ?_
  decide +kernel

theorem step130918 : Forces 14 118 14 [1,2,0,11,0,10,8,0,6,13,7,5,4] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step82842 : Forces 14 118 13 [1,2,0,11,0,10,8,0,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step130914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130915⟩, True.intro⟩, step130916⟩, True.intro⟩, True.intro⟩, step130917⟩, True.intro⟩, step130918⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43862 : Forces 14 118 12 [1,2,0,11,0,10,8,0,6,0,7,5,4] [] Required := by
  refine advance 10 12 ?_ step82842
  decide +kernel

theorem step130919 : Forces 14 118 14 [1,2,0,0,11,10,8,0,6,0,7,5,4] [13] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step130920 : Forces 14 118 14 [1,2,13,0,11,10,8,0,6,0,7,5,4] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step159717 : Forces 14 118 15 [1,2,0,13,11,10,8,0,6,0,7,5,4] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step159718 : Forces 14 118 15 [1,2,14,13,11,10,8,0,6,0,7,5,4] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step173296 : Forces 14 118 16 [1,2,0,13,11,10,8,14,6,0,7,5,4] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step173297 : Forces 14 118 16 [1,2,15,13,11,10,8,14,6,0,7,5,4] [] Required := by
  refine collision 2 4 6 9 28 ?_
  decide +kernel

theorem step173298 : Forces 14 118 16 [1,2,0,13,11,10,8,14,6,15,7,5,4] [] Required := by
  refine collision 6 8 9 11 22 ?_
  decide +kernel

theorem step159719 : Forces 14 118 15 [1,2,0,13,11,10,8,14,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step173296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step173297⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step173298⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step159720 : Forces 14 118 15 [1,2,0,13,11,10,8,0,6,14,7,5,4] [] Required := by
  refine collision 4 6 9 11 21 ?_
  decide +kernel

theorem step130921 : Forces 14 118 14 [1,2,0,13,11,10,8,0,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step159717 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step159718⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step159719⟩, True.intro⟩, step159720⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step130922 : Forces 14 118 14 [1,2,0,0,11,10,8,13,6,0,7,5,4] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step130923 : Forces 14 118 14 [1,2,0,0,11,10,8,0,6,13,7,5,4] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step82843 : Forces 14 118 13 [1,2,0,0,11,10,8,0,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step130919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step130920⟩, step130921⟩, True.intro⟩, True.intro⟩, True.intro⟩, step130922⟩, True.intro⟩, step130923⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step43863 : Forces 14 118 12 [1,2,0,0,11,10,8,0,6,0,7,5,4] [] Required := by
  refine advance 10 12 ?_ step82843
  decide +kernel

theorem step43864 : Forces 14 118 12 [1,2,0,0,0,10,8,11,6,0,7,5,4] [] Required := by
  refine priced 9 [(1,p 0x6cc524529044d24418820c2),(1,p 0x52943491c318818c2),(1,p 0x162108)] ?_
  decide +kernel

theorem step43865 : Forces 14 118 12 [1,2,0,0,0,10,8,0,6,11,7,5,4] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step23266 : Forces 14 118 11 [1,2,0,0,0,10,8,0,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step43860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step43861⟩, step43862⟩, step43863⟩, True.intro⟩, True.intro⟩, step43864⟩, True.intro⟩, step43865⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23267 : Forces 14 118 11 [1,2,0,0,0,0,8,10,6,0,7,5,4] [] Required := by
  refine collision 7 9 10 13 16 ?_
  decide +kernel

theorem step23268 : Forces 14 118 11 [1,2,0,0,0,0,8,0,6,10,7,5,4] [] Required := by
  refine collision 8 10 10 13 16 ?_
  decide +kernel

theorem step12473 : Forces 14 118 10 [1,2,0,0,0,0,8,0,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step23262 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23263⟩, step23264⟩, step23265⟩, step23266⟩, True.intro⟩, step23267⟩, True.intro⟩, step23268⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5794 : Forces 14 118 9 [1,2,0,0,0,0,8,0,6,0,7,5,4] [] Required := by
  refine advance 11 13 ?_ step12473
  decide +kernel

theorem step5795 : Forces 14 118 9 [1,2,0,0,0,0,0,8,6,0,7,5,4] [] Required := by
  refine priced 9999 [(833,p 0x6cd52462904d344d2c518828c2),(834,p 0x529444d2c91c318818c2),(1666,p 0x1e6962108)] ?_
  decide +kernel

theorem step5796 : Forces 14 118 9 [1,2,0,0,0,0,0,0,6,8,7,5,4] [] Required := by
  refine priced 58 [(4,p 0x1755344f34518828c2),(2,p 0x154d13cd24418820c2),(2,p 0x1344f3491c318818c2)] ?_
  decide +kernel

theorem step2439 : Forces 14 118 8 [1,2,0,0,0,0,0,0,6,0,7,5,4] [] Required := by
  refine splitGap ?_ step5789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step5790⟩, step5791⟩, step5792⟩, step5793⟩, step5794⟩, step5795⟩, True.intro⟩, step5796⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2440 : Forces 14 118 8 [1,2,0,0,0,0,0,0,0,6,0,5,4] [7] Required := by
  refine priced 58 [(4,p 0x366ad46d755344f34518828c2),(2,p 0x366ad45554d13cd24418820c2),(2,p 0x6ad64d344f3491c318818c2)] ?_
  decide +kernel

theorem step2441 : Forces 14 118 8 [1,2,7,0,0,0,0,0,0,6,0,5,4] [] Required := by
  refine collision 1 3 11 13 9 ?_
  decide +kernel

theorem step2442 : Forces 14 118 8 [1,2,0,7,0,0,0,0,0,6,0,5,4] [] Required := by
  refine priced 16 [(1,p 0x1b356a36baa9a2394834518828c2),(1,p 0x1b356a2aaa689e314824418820c2)] ?_
  decide +kernel

end Pure14L118
