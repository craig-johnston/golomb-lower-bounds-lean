import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step30149 : Forces 14 118 11 [1,3,0,0,0,0,8,0,5,0,6,7,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524b94839344f34518828c2),(2,p 0x6ca524a9283913cd24418820c2),(2,p 0xa528990838f3491c318818c2)] ?_
  decide +kernel

theorem step30150 : Forces 14 118 11 [1,3,10,0,0,0,8,0,5,0,6,7,2] [] Required := by
  refine collision 1 3 10 12 13 ?_
  decide +kernel

theorem step55539 : Forces 14 118 12 [1,3,0,10,0,0,8,0,5,0,6,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step55540 : Forces 14 118 12 [1,3,11,10,0,0,8,0,5,0,6,7,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step95769 : Forces 14 118 13 [1,3,0,10,11,0,8,0,5,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step95770 : Forces 14 118 13 [1,3,12,10,11,0,8,0,5,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step163875 : Forces 14 118 15 [1,3,0,10,11,12,8,0,5,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step163876 : Forces 14 118 15 [1,3,14,10,11,12,8,0,5,0,6,7,2] [] Required := by
  refine priced 9 [(1,p 0x366a9254941c4a0c),(2,p 0x4210)] ?_
  decide +kernel

theorem step181535 : Forces 14 118 17 [1,3,0,10,11,12,8,14,5,0,6,7,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181536 : Forces 14 118 17 [1,3,16,10,11,12,8,14,5,0,6,7,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step181537 : Forces 14 118 17 [1,3,0,10,11,12,8,14,5,16,6,7,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step174882 : Forces 14 118 16 [1,3,0,10,11,12,8,14,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step181535 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181536⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181537⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163877 : Forces 14 118 15 [1,3,0,10,11,12,8,14,5,0,6,7,2] [] Required := by
  refine advance 10 13 ?_ step174882
  decide +kernel

theorem step163878 : Forces 14 118 15 [1,3,0,10,11,12,8,0,5,14,6,7,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step137797 : Forces 14 118 14 [1,3,0,10,11,12,8,0,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step163875 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163876⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163877⟩, True.intro⟩, step163878⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95771 : Forces 14 118 13 [1,3,0,10,11,12,8,0,5,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step137797
  decide +kernel

theorem step163879 : Forces 14 118 15 [1,3,0,10,11,0,8,12,5,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step163880 : Forces 14 118 15 [1,3,14,10,11,0,8,12,5,0,6,7,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step163881 : Forces 14 118 15 [1,3,0,10,11,14,8,12,5,0,6,7,2] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step163882 : Forces 14 118 15 [1,3,0,10,11,0,8,12,5,14,6,7,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step137798 : Forces 14 118 14 [1,3,0,10,11,0,8,12,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step163879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163880⟩, True.intro⟩, True.intro⟩, step163881⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163882⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95772 : Forces 14 118 13 [1,3,0,10,11,0,8,12,5,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step137798
  decide +kernel

theorem step95773 : Forces 14 118 13 [1,3,0,10,11,0,8,0,5,12,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c8314398834518828c2),(2,p 0x2a4a0e447314318824418820c2),(2,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step55541 : Forces 14 118 12 [1,3,0,10,11,0,8,0,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step95769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95770⟩, True.intro⟩, True.intro⟩, step95771⟩, True.intro⟩, step95772⟩, True.intro⟩, step95773⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95774 : Forces 14 118 13 [1,3,0,10,0,11,8,0,5,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step95775 : Forces 14 118 13 [1,3,12,10,0,11,8,0,5,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step163883 : Forces 14 118 15 [1,3,0,10,12,11,8,0,5,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step181538 : Forces 14 118 17 [1,3,14,10,12,11,8,0,5,0,6,7,2] [16] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a),(2,p 0x36529254941c420c),(2,p 0x294a26420e)] ?_
  decide +kernel

theorem step181539 : Forces 14 118 17 [1,3,14,10,12,11,8,16,5,0,6,7,2] [] Required := by
  refine collision 2 4 6 8 24 ?_
  decide +kernel

theorem step181540 : Forces 14 118 17 [1,3,14,10,12,11,8,0,5,16,6,7,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step174883 : Forces 14 118 16 [1,3,14,10,12,11,8,0,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step181538 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181539⟩, True.intro⟩, step181540⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163884 : Forces 14 118 15 [1,3,14,10,12,11,8,0,5,0,6,7,2] [] Required := by
  refine advance 10 13 ?_ step174883
  decide +kernel

theorem step163885 : Forces 14 118 15 [1,3,0,10,12,11,8,14,5,0,6,7,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step163886 : Forces 14 118 15 [1,3,0,10,12,11,8,0,5,14,6,7,2] [] Required := by
  refine collision 5 7 8 10 19 ?_
  decide +kernel

theorem step137799 : Forces 14 118 14 [1,3,0,10,12,11,8,0,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step163883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163884⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163885⟩, True.intro⟩, step163886⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95776 : Forces 14 118 13 [1,3,0,10,12,11,8,0,5,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step137799
  decide +kernel

theorem step163887 : Forces 14 118 15 [1,3,0,10,0,11,8,12,5,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step163888 : Forces 14 118 15 [1,3,14,10,0,11,8,12,5,0,6,7,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step163889 : Forces 14 118 15 [1,3,0,10,14,11,8,12,5,0,6,7,2] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step163890 : Forces 14 118 15 [1,3,0,10,0,11,8,12,5,14,6,7,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step137800 : Forces 14 118 14 [1,3,0,10,0,11,8,12,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step163887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163888⟩, True.intro⟩, step163889⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163890⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95777 : Forces 14 118 13 [1,3,0,10,0,11,8,12,5,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step137800
  decide +kernel

theorem step95778 : Forces 14 118 13 [1,3,0,10,0,11,8,0,5,12,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250622394834518828c2),(2,p 0x2a4a0e21061e314824418820c2),(2,p 0x4c841c314a1c318818c2)] ?_
  decide +kernel

theorem step55542 : Forces 14 118 12 [1,3,0,10,0,11,8,0,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step95774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95775⟩, True.intro⟩, step95776⟩, True.intro⟩, True.intro⟩, step95777⟩, True.intro⟩, step95778⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95779 : Forces 14 118 13 [1,3,0,10,0,0,8,11,5,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step95780 : Forces 14 118 13 [1,3,12,10,0,0,8,11,5,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step163891 : Forces 14 118 15 [1,3,0,10,12,0,8,11,5,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step163892 : Forces 14 118 15 [1,3,14,10,12,0,8,11,5,0,6,7,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step163893 : Forces 14 118 15 [1,3,0,10,12,14,8,11,5,0,6,7,2] [] Required := by
  refine collision 3 5 5 7 22 ?_
  decide +kernel

theorem step163894 : Forces 14 118 15 [1,3,0,10,12,0,8,11,5,14,6,7,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step137801 : Forces 14 118 14 [1,3,0,10,12,0,8,11,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step163891 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163892⟩, True.intro⟩, True.intro⟩, step163893⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163894⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95781 : Forces 14 118 13 [1,3,0,10,12,0,8,11,5,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step137801
  decide +kernel

theorem step163895 : Forces 14 118 15 [1,3,0,10,0,12,8,11,5,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step163896 : Forces 14 118 15 [1,3,14,10,0,12,8,11,5,0,6,7,2] [] Required := by
  refine collision 2 4 6 9 24 ?_
  decide +kernel

theorem step163897 : Forces 14 118 15 [1,3,0,10,14,12,8,11,5,0,6,7,2] [] Required := by
  refine collision 3 5 6 9 24 ?_
  decide +kernel

theorem step163898 : Forces 14 118 15 [1,3,0,10,0,12,8,11,5,14,6,7,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step137802 : Forces 14 118 14 [1,3,0,10,0,12,8,11,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step163895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163896⟩, True.intro⟩, step163897⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163898⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95782 : Forces 14 118 13 [1,3,0,10,0,12,8,11,5,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step137802
  decide +kernel

theorem step95783 : Forces 14 118 13 [1,3,0,10,0,0,8,11,5,12,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x9a2394834518828c2),(2,p 0x89e314824418820c2),(2,p 0x1e314a1c318818c2)] ?_
  decide +kernel

theorem step55543 : Forces 14 118 12 [1,3,0,10,0,0,8,11,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step95779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95780⟩, True.intro⟩, step95781⟩, step95782⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95783⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55544 : Forces 14 118 12 [1,3,0,10,0,0,8,0,5,11,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step30151 : Forces 14 118 11 [1,3,0,10,0,0,8,0,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step55539 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55540⟩, True.intro⟩, step55541⟩, step55542⟩, True.intro⟩, step55543⟩, True.intro⟩, step55544⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55545 : Forces 14 118 12 [1,3,0,0,10,0,8,0,5,0,6,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step55546 : Forces 14 118 12 [1,3,11,0,10,0,8,0,5,0,6,7,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step95784 : Forces 14 118 13 [1,3,0,11,10,0,8,0,5,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step95785 : Forces 14 118 13 [1,3,12,11,10,0,8,0,5,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step163899 : Forces 14 118 15 [1,3,0,11,10,12,8,0,5,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step181541 : Forces 14 118 17 [1,3,14,11,10,12,8,0,5,0,6,7,2] [16] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a),(2,p 0x36529254941c420c),(2,p 0x294a26420e)] ?_
  decide +kernel

theorem step181542 : Forces 14 118 17 [1,3,14,11,10,12,8,16,5,0,6,7,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step181543 : Forces 14 118 17 [1,3,14,11,10,12,8,0,5,16,6,7,2] [] Required := by
  refine collision 0 4 9 12 29 ?_
  decide +kernel

theorem step174884 : Forces 14 118 16 [1,3,14,11,10,12,8,0,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step181541 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181542⟩, True.intro⟩, step181543⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163900 : Forces 14 118 15 [1,3,14,11,10,12,8,0,5,0,6,7,2] [] Required := by
  refine advance 10 13 ?_ step174884
  decide +kernel

theorem step163901 : Forces 14 118 15 [1,3,0,11,10,12,8,14,5,0,6,7,2] [] Required := by
  refine collision 4 6 6 8 22 ?_
  decide +kernel

theorem step163902 : Forces 14 118 15 [1,3,0,11,10,12,8,0,5,14,6,7,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step137803 : Forces 14 118 14 [1,3,0,11,10,12,8,0,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step163899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163900⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163901⟩, True.intro⟩, step163902⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95786 : Forces 14 118 13 [1,3,0,11,10,12,8,0,5,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step137803
  decide +kernel

theorem step163903 : Forces 14 118 15 [1,3,0,11,10,0,8,12,5,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step163904 : Forces 14 118 15 [1,3,14,11,10,0,8,12,5,0,6,7,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step181544 : Forces 14 118 17 [1,3,0,11,10,14,8,12,5,0,6,7,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181545 : Forces 14 118 17 [1,3,16,11,10,14,8,12,5,0,6,7,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step181546 : Forces 14 118 17 [1,3,0,11,10,14,8,12,5,16,6,7,2] [] Required := by
  refine collision 5 7 9 11 22 ?_
  decide +kernel

theorem step174885 : Forces 14 118 16 [1,3,0,11,10,14,8,12,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step181544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181545⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181546⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163905 : Forces 14 118 15 [1,3,0,11,10,14,8,12,5,0,6,7,2] [] Required := by
  refine advance 10 13 ?_ step174885
  decide +kernel

theorem step163906 : Forces 14 118 15 [1,3,0,11,10,0,8,12,5,14,6,7,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step137804 : Forces 14 118 14 [1,3,0,11,10,0,8,12,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step163903 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163904⟩, True.intro⟩, True.intro⟩, step163905⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163906⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95787 : Forces 14 118 13 [1,3,0,11,10,0,8,12,5,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step137804
  decide +kernel

theorem step95788 : Forces 14 118 13 [1,3,0,11,10,0,8,0,5,12,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e4c8314398834518828c2),(2,p 0x2a4a0e447314318824418820c2),(2,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step55547 : Forces 14 118 12 [1,3,0,11,10,0,8,0,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step95784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95785⟩, True.intro⟩, True.intro⟩, step95786⟩, True.intro⟩, step95787⟩, True.intro⟩, step95788⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95789 : Forces 14 118 13 [1,3,0,0,10,11,8,0,5,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step95790 : Forces 14 118 13 [1,3,12,0,10,11,8,0,5,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step163907 : Forces 14 118 15 [1,3,0,12,10,11,8,0,5,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step163908 : Forces 14 118 15 [1,3,14,12,10,11,8,0,5,0,6,7,2] [] Required := by
  refine collision 1 4 4 7 29 ?_
  decide +kernel

theorem step163909 : Forces 14 118 15 [1,3,0,12,10,11,8,14,5,0,6,7,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step163910 : Forces 14 118 15 [1,3,0,12,10,11,8,0,5,14,6,7,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step137805 : Forces 14 118 14 [1,3,0,12,10,11,8,0,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step163907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163908⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163909⟩, True.intro⟩, step163910⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95791 : Forces 14 118 13 [1,3,0,12,10,11,8,0,5,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step137805
  decide +kernel

theorem step163911 : Forces 14 118 15 [1,3,0,0,10,11,8,12,5,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step163912 : Forces 14 118 15 [1,3,14,0,10,11,8,12,5,0,6,7,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step181547 : Forces 14 118 17 [1,3,0,14,10,11,8,12,5,0,6,7,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181548 : Forces 14 118 17 [1,3,16,14,10,11,8,12,5,0,6,7,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step181549 : Forces 14 118 17 [1,3,0,14,10,11,8,12,5,16,6,7,2] [] Required := by
  refine collision 5 8 9 13 31 ?_
  decide +kernel

theorem step174886 : Forces 14 118 16 [1,3,0,14,10,11,8,12,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step181547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181548⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181549⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163913 : Forces 14 118 15 [1,3,0,14,10,11,8,12,5,0,6,7,2] [] Required := by
  refine advance 10 13 ?_ step174886
  decide +kernel

theorem step163914 : Forces 14 118 15 [1,3,0,0,10,11,8,12,5,14,6,7,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step137806 : Forces 14 118 14 [1,3,0,0,10,11,8,12,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step163911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163912⟩, step163913⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163914⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95792 : Forces 14 118 13 [1,3,0,0,10,11,8,12,5,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step137806
  decide +kernel

theorem step95793 : Forces 14 118 13 [1,3,0,0,10,11,8,0,5,12,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x2e520e250610828f34518828c2),(2,p 0x15250710830d24418820c2),(2,p 0x99083891c318818c2)] ?_
  decide +kernel

theorem step55548 : Forces 14 118 12 [1,3,0,0,10,11,8,0,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step95789 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95790⟩, step95791⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95792⟩, True.intro⟩, step95793⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95794 : Forces 14 118 13 [1,3,0,0,10,0,8,11,5,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c990628f34518828c2),(2,p 0xd94a48a52088e628d24418820c2),(2,p 0xa52878c62891c318818c2)] ?_
  decide +kernel

theorem step95795 : Forces 14 118 13 [1,3,12,0,10,0,8,11,5,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step163915 : Forces 14 118 15 [1,3,0,12,10,0,8,11,5,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step163916 : Forces 14 118 15 [1,3,14,12,10,0,8,11,5,0,6,7,2] [] Required := by
  refine priced 5 [(1,p 0x1729491e318a),(2,p 0xa528318c)] ?_
  decide +kernel

theorem step163917 : Forces 14 118 15 [1,3,0,12,10,14,8,11,5,0,6,7,2] [] Required := by
  refine collision 4 6 6 9 24 ?_
  decide +kernel

theorem step163918 : Forces 14 118 15 [1,3,0,12,10,0,8,11,5,14,6,7,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step137807 : Forces 14 118 14 [1,3,0,12,10,0,8,11,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step163915 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163916⟩, True.intro⟩, True.intro⟩, step163917⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163918⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95796 : Forces 14 118 13 [1,3,0,12,10,0,8,11,5,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step137807
  decide +kernel

theorem step95797 : Forces 14 118 13 [1,3,0,0,10,12,8,11,5,0,6,7,2] [] Required := by
  refine priced 10000 [(3333,p 0xb94a48b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step95798 : Forces 14 118 13 [1,3,0,0,10,0,8,11,5,12,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x990628f34518828c2),(2,p 0x88e628d24418820c2),(2,p 0x78c62891c318818c2)] ?_
  decide +kernel

theorem step55549 : Forces 14 118 12 [1,3,0,0,10,0,8,11,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step95794 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95795⟩, step95796⟩, True.intro⟩, step95797⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95798⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55550 : Forces 14 118 12 [1,3,0,0,10,0,8,0,5,11,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step30152 : Forces 14 118 11 [1,3,0,0,10,0,8,0,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step55545 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55546⟩, step55547⟩, True.intro⟩, step55548⟩, True.intro⟩, step55549⟩, True.intro⟩, step55550⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55551 : Forces 14 118 12 [1,3,0,0,0,10,8,0,5,0,6,7,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c4a0c44f34518828c2),(2,p 0x36529254941c420c3cd24418820c2),(2,p 0x294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step55552 : Forces 14 118 12 [1,3,11,0,0,10,8,0,5,0,6,7,2] [] Required := by
  refine collision 0 3 10 13 15 ?_
  decide +kernel

theorem step95799 : Forces 14 118 13 [1,3,0,11,0,10,8,0,5,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step95800 : Forces 14 118 13 [1,3,12,11,0,10,8,0,5,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step163919 : Forces 14 118 15 [1,3,0,11,12,10,8,0,5,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step163920 : Forces 14 118 15 [1,3,14,11,12,10,8,0,5,0,6,7,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step163921 : Forces 14 118 15 [1,3,0,11,12,10,8,14,5,0,6,7,2] [] Required := by
  refine collision 4 6 6 8 22 ?_
  decide +kernel

theorem step163922 : Forces 14 118 15 [1,3,0,11,12,10,8,0,5,14,6,7,2] [] Required := by
  refine priced 58 [(4,p 0xb948389418420a34518828c2),(2,p 0x54941c420c24418820c2),(2,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step137808 : Forces 14 118 14 [1,3,0,11,12,10,8,0,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step163919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163920⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163921⟩, True.intro⟩, step163922⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95801 : Forces 14 118 13 [1,3,0,11,12,10,8,0,5,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step137808
  decide +kernel

theorem step163923 : Forces 14 118 15 [1,3,0,11,0,10,8,12,5,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step163924 : Forces 14 118 15 [1,3,14,11,0,10,8,12,5,0,6,7,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step163925 : Forces 14 118 15 [1,3,0,11,14,10,8,12,5,0,6,7,2] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step163926 : Forces 14 118 15 [1,3,0,11,0,10,8,12,5,14,6,7,2] [] Required := by
  refine collision 6 8 9 11 20 ?_
  decide +kernel

theorem step137809 : Forces 14 118 14 [1,3,0,11,0,10,8,12,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step163923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163924⟩, True.intro⟩, step163925⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163926⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95802 : Forces 14 118 13 [1,3,0,11,0,10,8,12,5,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step137809
  decide +kernel

theorem step95803 : Forces 14 118 13 [1,3,0,11,0,10,8,0,5,12,6,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step55553 : Forces 14 118 12 [1,3,0,11,0,10,8,0,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step95799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95800⟩, True.intro⟩, step95801⟩, True.intro⟩, True.intro⟩, step95802⟩, True.intro⟩, step95803⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95804 : Forces 14 118 13 [1,3,0,0,11,10,8,0,5,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step95805 : Forces 14 118 13 [1,3,12,0,11,10,8,0,5,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step163927 : Forces 14 118 15 [1,3,0,12,11,10,8,0,5,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step163928 : Forces 14 118 15 [1,3,14,12,11,10,8,0,5,0,6,7,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step181550 : Forces 14 118 17 [1,3,0,12,11,10,8,14,5,0,6,7,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step181551 : Forces 14 118 17 [1,3,16,12,11,10,8,14,5,0,6,7,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step181552 : Forces 14 118 17 [1,3,0,12,11,10,8,14,5,16,6,7,2] [] Required := by
  refine collision 4 7 9 12 29 ?_
  decide +kernel

theorem step174887 : Forces 14 118 16 [1,3,0,12,11,10,8,14,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step181550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181551⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181552⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163929 : Forces 14 118 15 [1,3,0,12,11,10,8,14,5,0,6,7,2] [] Required := by
  refine advance 10 13 ?_ step174887
  decide +kernel

theorem step163930 : Forces 14 118 15 [1,3,0,12,11,10,8,0,5,14,6,7,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step137810 : Forces 14 118 14 [1,3,0,12,11,10,8,0,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step163927 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163928⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163929⟩, True.intro⟩, step163930⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95806 : Forces 14 118 13 [1,3,0,12,11,10,8,0,5,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step137810
  decide +kernel

theorem step163931 : Forces 14 118 15 [1,3,0,0,11,10,8,12,5,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x366a922d4814a38f34518828c2),(2,p 0x1b294914a40d24418820c2),(2,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step163932 : Forces 14 118 15 [1,3,14,0,11,10,8,12,5,0,6,7,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step163933 : Forces 14 118 15 [1,3,0,14,11,10,8,12,5,0,6,7,2] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step163934 : Forces 14 118 15 [1,3,0,0,11,10,8,12,5,14,6,7,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step137811 : Forces 14 118 14 [1,3,0,0,11,10,8,12,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step163931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163932⟩, step163933⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163934⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95807 : Forces 14 118 13 [1,3,0,0,11,10,8,12,5,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step137811
  decide +kernel

theorem step95808 : Forces 14 118 13 [1,3,0,0,11,10,8,0,5,12,6,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step55554 : Forces 14 118 12 [1,3,0,0,11,10,8,0,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step95804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95805⟩, step95806⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95807⟩, True.intro⟩, step95808⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95809 : Forces 14 118 13 [1,3,0,0,0,10,8,11,5,0,6,7,2] [12] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e44f34518828c2),(2,p 0x6ca52452903cd24418820c2),(2,p 0x52943491c318818c2)] ?_
  decide +kernel

theorem step95810 : Forces 14 118 13 [1,3,12,0,0,10,8,11,5,0,6,7,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step163935 : Forces 14 118 15 [1,3,0,12,0,10,8,11,5,0,6,7,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step163936 : Forces 14 118 15 [1,3,14,12,0,10,8,11,5,0,6,7,2] [] Required := by
  refine collision 1 4 5 8 29 ?_
  decide +kernel

theorem step163937 : Forces 14 118 15 [1,3,0,12,14,10,8,11,5,0,6,7,2] [] Required := by
  refine collision 4 6 6 9 24 ?_
  decide +kernel

theorem step163938 : Forces 14 118 15 [1,3,0,12,0,10,8,11,5,14,6,7,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step137812 : Forces 14 118 14 [1,3,0,12,0,10,8,11,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step163935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163936⟩, True.intro⟩, step163937⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163938⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95811 : Forces 14 118 13 [1,3,0,12,0,10,8,11,5,0,6,7,2] [] Required := by
  refine advance 10 12 ?_ step137812
  decide +kernel

theorem step95812 : Forces 14 118 13 [1,3,0,0,12,10,8,11,5,0,6,7,2] [] Required := by
  refine priced 10000 [(3333,p 0xb94a48b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step95813 : Forces 14 118 13 [1,3,0,0,0,10,8,11,5,12,6,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step55555 : Forces 14 118 12 [1,3,0,0,0,10,8,11,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step95809 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95810⟩, step95811⟩, step95812⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95813⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55556 : Forces 14 118 12 [1,3,0,0,0,10,8,0,5,11,6,7,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c4a0c44f34518828c2),(2,p 0x54941c420c3cd24418820c2),(2,p 0x26420e3491c318818c2)] ?_
  decide +kernel

theorem step30153 : Forces 14 118 11 [1,3,0,0,0,10,8,0,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step55551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55552⟩, step55553⟩, step55554⟩, True.intro⟩, True.intro⟩, step55555⟩, True.intro⟩, step55556⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30154 : Forces 14 118 11 [1,3,0,0,0,0,8,10,5,0,6,7,2] [] Required := by
  refine collision 7 9 10 13 15 ?_
  decide +kernel

theorem step30155 : Forces 14 118 11 [1,3,0,0,0,0,8,0,5,10,6,7,2] [] Required := by
  refine collision 8 10 10 13 15 ?_
  decide +kernel

theorem step16382 : Forces 14 118 10 [1,3,0,0,0,0,8,0,5,0,6,7,2] [] Required := by
  refine splitGap ?_ step30149 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30150⟩, step30151⟩, step30152⟩, step30153⟩, True.intro⟩, step30154⟩, True.intro⟩, step30155⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7950 : Forces 14 118 9 [1,3,0,0,0,0,8,0,5,0,6,7,2] [] Required := by
  refine advance 11 13 ?_ step16382
  decide +kernel

theorem step7951 : Forces 14 118 9 [1,3,0,0,0,0,0,8,5,0,6,7,2] [] Required := by
  refine collision 7 9 10 12 13 ?_
  decide +kernel

theorem step7952 : Forces 14 118 9 [1,3,0,0,0,0,0,0,5,8,6,7,2] [] Required := by
  refine collision 8 10 10 12 13 ?_
  decide +kernel

theorem step3345 : Forces 14 118 8 [1,3,0,0,0,0,0,0,5,0,0,6,2] [7] Required := by
  refine priced 58 [(4,p 0x36d9aa49755344f34518828c2),(2,p 0x36d94a4954d13cd24418820c2),(2,p 0xd94a51344f3491c318818c2)] ?_
  decide +kernel

theorem step3346 : Forces 14 118 8 [1,3,7,0,0,0,0,0,5,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x5ca52889e6962108)] ?_
  decide +kernel

theorem step16383 : Forces 14 118 10 [1,3,0,7,0,0,0,0,5,0,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa9a2394834518828c2),(2,p 0x1b6ca524aa689e314824418820c2),(2,p 0x1b294a2689e314a1c318818c2)] ?_
  decide +kernel

theorem step16384 : Forces 14 118 10 [1,3,9,7,0,0,0,0,5,0,0,6,2] [] Required := by
  refine priced 3 [(1,p 0x1b54a5249a279a2948)] ?_
  decide +kernel

theorem step30156 : Forces 14 118 11 [1,3,0,7,9,0,0,0,5,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925d54c8314398834518828c2),(2,p 0xdb65292553447314318824418820c2),(2,p 0x1b294a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step30157 : Forces 14 118 11 [1,3,10,7,9,0,0,0,5,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0x1b6cd524baa99062873103186),(2,p 0xdb652925534473143188),(2,p 0x1b294a2689e318a)] ?_
  decide +kernel

theorem step30158 : Forces 14 118 11 [1,3,0,7,9,10,0,0,5,0,0,6,2] [] Required := by
  refine priced 10000 [(455,p 0x6db35492ea92730939441c834618830c2),(454,p 0x6db35492ea92730839439c834518828c2)] ?_
  decide +kernel

theorem step55557 : Forces 14 118 12 [1,3,0,7,9,0,10,0,5,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c8314398834518828c2),(2,p 0x6db29492a4a0e447314318824418820c2),(2,p 0xd94a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step55558 : Forces 14 118 12 [1,3,11,7,9,0,10,0,5,0,0,6,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step55559 : Forces 14 118 12 [1,3,0,7,9,11,10,0,5,0,0,6,2] [] Required := by
  refine priced 10000 [(455,p 0x36d9aa4972907128309414420834618830c2),(454,p 0x1b6cd524b948389418420a34518828c2)] ?_
  decide +kernel

theorem step55560 : Forces 14 118 12 [1,3,0,7,9,0,10,11,5,0,0,6,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step55561 : Forces 14 118 12 [1,3,0,7,9,0,10,0,5,11,0,6,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step95814 : Forces 14 118 13 [1,3,0,7,9,0,10,0,5,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step95815 : Forces 14 118 13 [1,3,12,7,9,0,10,0,5,0,11,6,2] [] Required := by
  refine collision 2 4 10 13 19 ?_
  decide +kernel

theorem step137813 : Forces 14 118 14 [1,3,0,7,9,12,10,0,5,0,11,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step137814 : Forces 14 118 14 [1,3,13,7,9,12,10,0,5,0,11,6,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step137815 : Forces 14 118 14 [1,3,0,7,9,12,10,13,5,0,11,6,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step137816 : Forces 14 118 14 [1,3,0,7,9,12,10,0,5,13,11,6,2] [] Required := by
  refine priced 7 [(1,p 0x54941c4a0c2c418820c2)] ?_
  decide +kernel

theorem step95816 : Forces 14 118 13 [1,3,0,7,9,12,10,0,5,0,11,6,2] [] Required := by
  refine splitGap ?_ step137813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137814⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137815⟩, True.intro⟩, step137816⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95817 : Forces 14 118 13 [1,3,0,7,9,0,10,12,5,0,11,6,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step95818 : Forces 14 118 13 [1,3,0,7,9,0,10,0,5,12,11,6,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step55562 : Forces 14 118 12 [1,3,0,7,9,0,10,0,5,0,11,6,2] [] Required := by
  refine splitGap ?_ step95814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95815⟩, True.intro⟩, True.intro⟩, step95816⟩, True.intro⟩, step95817⟩, True.intro⟩, step95818⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30159 : Forces 14 118 11 [1,3,0,7,9,0,10,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step55557 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55558⟩, True.intro⟩, True.intro⟩, step55559⟩, True.intro⟩, step55560⟩, True.intro⟩, step55561⟩, step55562⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55563 : Forces 14 118 12 [1,3,0,7,9,0,0,10,5,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a4154c8314398834518828c2),(2,p 0x6db294914a413447314318824418820c2),(2,p 0x6ca52889e318a1c318818c2)] ?_
  decide +kernel

theorem step55564 : Forces 14 118 12 [1,3,11,7,9,0,0,10,5,0,0,6,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step55565 : Forces 14 118 12 [1,3,0,7,9,11,0,10,5,0,0,6,2] [] Required := by
  refine priced 10003 [(741,p 0x36d9aa48d520a92730939441c834618830c2),(185,p 0x6d529492641cc24418820c2),(185,p 0xb5ac39ce),(370,p 0x5ad6)] ?_
  decide +kernel

theorem step95819 : Forces 14 118 13 [1,3,0,7,9,0,11,10,5,0,0,6,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step95820 : Forces 14 118 13 [1,3,12,7,9,0,11,10,5,0,0,6,2] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step95821 : Forces 14 118 13 [1,3,0,7,9,12,11,10,5,0,0,6,2] [] Required := by
  refine collision 4 6 6 8 21 ?_
  decide +kernel

theorem step95822 : Forces 14 118 13 [1,3,0,7,9,0,11,10,5,12,0,6,2] [] Required := by
  refine priced 5001 [(128,p 0x1b356a1ab48d5a05ace549314418834618830c2),(214,p 0xd9ab50d5a45ad04c831431882c518828c2),(171,p 0x6cd5a85ad24c831431882c518828c2)] ?_
  decide +kernel

theorem step137817 : Forces 14 118 14 [1,3,0,7,9,0,11,10,5,0,12,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step137818 : Forces 14 118 14 [1,3,13,7,9,0,11,10,5,0,12,6,2] [] Required := by
  refine collision 2 4 10 13 20 ?_
  decide +kernel

theorem step137819 : Forces 14 118 14 [1,3,0,7,9,13,11,10,5,0,12,6,2] [] Required := by
  refine priced 12 [(1,p 0xd9aa48c520528e34618830c2)] ?_
  decide +kernel

theorem step137820 : Forces 14 118 14 [1,3,0,7,9,0,11,10,5,13,12,6,2] [] Required := by
  refine collision 8 10 10 12 18 ?_
  decide +kernel

theorem step95823 : Forces 14 118 13 [1,3,0,7,9,0,11,10,5,0,12,6,2] [] Required := by
  refine splitGap ?_ step137817 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137818⟩, True.intro⟩, True.intro⟩, step137819⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137820⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55566 : Forces 14 118 12 [1,3,0,7,9,0,11,10,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step95819 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95820⟩, True.intro⟩, True.intro⟩, step95821⟩, True.intro⟩, True.intro⟩, True.intro⟩, step95822⟩, step95823⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step55567 : Forces 14 118 12 [1,3,0,7,9,0,0,10,5,11,0,6,2] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step95824 : Forces 14 118 13 [1,3,0,7,9,0,0,10,5,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b354916a4154c8314398834518828c2),(2,p 0x1b294914a413447314318824418820c2),(2,p 0xa52889e318a1c318818c2)] ?_
  decide +kernel

theorem step95825 : Forces 14 118 13 [1,3,12,7,9,0,0,10,5,0,11,6,2] [] Required := by
  refine collision 2 4 10 13 19 ?_
  decide +kernel

theorem step95826 : Forces 14 118 13 [1,3,0,7,9,12,0,10,5,0,11,6,2] [] Required := by
  refine priced 9997 [(417,p 0xd9aa48d520a92730939441c834618830c2),(416,p 0xd9aa48b520a92730939439c834618830c2)] ?_
  decide +kernel

theorem step137821 : Forces 14 118 14 [1,3,0,7,9,0,12,10,5,0,11,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step137822 : Forces 14 118 14 [1,3,13,7,9,0,12,10,5,0,11,6,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step137823 : Forces 14 118 14 [1,3,0,7,9,13,12,10,5,0,11,6,2] [] Required := by
  refine collision 4 6 6 8 22 ?_
  decide +kernel

theorem step137824 : Forces 14 118 14 [1,3,0,7,9,0,12,10,5,13,11,6,2] [] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step95827 : Forces 14 118 13 [1,3,0,7,9,0,12,10,5,0,11,6,2] [] Required := by
  refine splitGap ?_ step137821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step137822⟩, True.intro⟩, True.intro⟩, step137823⟩, True.intro⟩, True.intro⟩, True.intro⟩, step137824⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step95828 : Forces 14 118 13 [1,3,0,7,9,0,0,10,5,12,11,6,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step55568 : Forces 14 118 12 [1,3,0,7,9,0,0,10,5,0,11,6,2] [] Required := by
  refine splitGap ?_ step95824 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step95825⟩, True.intro⟩, True.intro⟩, step95826⟩, step95827⟩, True.intro⟩, True.intro⟩, step95828⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30160 : Forces 14 118 11 [1,3,0,7,9,0,0,10,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step55563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step55564⟩, True.intro⟩, True.intro⟩, step55565⟩, step55566⟩, True.intro⟩, True.intro⟩, step55567⟩, step55568⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30161 : Forces 14 118 11 [1,3,0,7,9,0,0,0,5,10,0,6,2] [] Required := by
  refine priced 10 [(1,p 0x6cd5a86ad25d54c8314398834518828c2)] ?_
  decide +kernel

theorem step30162 : Forces 14 118 11 [1,3,0,7,9,0,0,0,5,0,10,6,2] [] Required := by
  refine collision 3 5 10 12 16 ?_
  decide +kernel

theorem step16385 : Forces 14 118 10 [1,3,0,7,9,0,0,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step30156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step30157⟩, True.intro⟩, True.intro⟩, step30158⟩, step30159⟩, step30160⟩, True.intro⟩, step30161⟩, step30162⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
