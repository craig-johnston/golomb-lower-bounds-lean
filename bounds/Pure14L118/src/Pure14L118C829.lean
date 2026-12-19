import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step20753 : Forces 14 118 10 [1,6,0,0,0,4,0,0,0,0,8,3,2] [9] Required := by
  refine priced 58 [(4,p 0xdb6baa49cc44f34518828c2),(2,p 0xdaaaa641cc3cd24418820c2),(2,p 0xaa69a239cc3491c318818c2)] ?_
  decide +kernel

theorem step20754 : Forces 14 118 10 [1,6,9,0,0,4,0,0,0,0,8,3,2] [] Required := by
  refine priced 1 [(1,p 0x154d11ce7162108)] ?_
  decide +kernel

theorem step38660 : Forces 14 118 11 [1,6,0,9,0,4,0,0,0,0,8,3,2] [10] Required := by
  refine priced 58 [(4,p 0x6db5d524e622394834518828c2),(2,p 0x6d555320e61e314824418820c2),(2,p 0x154d3447398314a1c318818c2)] ?_
  decide +kernel

theorem step38661 : Forces 14 118 11 [1,6,10,9,0,4,0,0,0,0,8,3,2] [] Required := by
  refine priced 8 [(1,p 0x6d74d11ce61a3148),(1,p 0x154d3447398314a),(1,p 0x154d33c7398314a)] ?_
  decide +kernel

theorem step38662 : Forces 14 118 11 [1,6,0,9,10,4,0,0,0,0,8,3,2] [] Required := by
  refine priced 9998 [(714,p 0x36daa992730839441c834618830c2),(1429,p 0x154d13c739818c6),(2143,p 0xaa64210)] ?_
  decide +kernel

theorem step38663 : Forces 14 118 11 [1,6,0,9,0,4,10,0,0,0,8,3,2] [] Required := by
  refine priced 9999 [(769,p 0x36ba64a0e25061e394824418820c2),(769,p 0x36aa64a0e21061e314824418820c2),(770,p 0x2a990840629418c6),(769,p 0xaa64210)] ?_
  decide +kernel

theorem step120887 : Forces 14 118 13 [1,6,0,9,0,4,0,10,0,0,8,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step120888 : Forces 14 118 13 [1,6,12,9,0,4,0,10,0,0,8,3,2] [] Required := by
  refine priced 10001 [(1765,p 0x36a92941120e61a3148),(588,p 0x2a99294111ce61a2948),(588,p 0xaa64a503c7398314a)] ?_
  decide +kernel

theorem step120889 : Forces 14 118 13 [1,6,0,9,12,4,0,10,0,0,8,3,2] [] Required := by
  refine priced 1 [(1,p 0xa92948739c18c6)] ?_
  decide +kernel

theorem step120890 : Forces 14 118 13 [1,6,0,9,0,4,12,10,0,0,8,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x6d525281e314824418820c2),(1666,p 0x5494a4294a)] ?_
  decide +kernel

theorem step170582 : Forces 14 118 15 [1,6,0,9,0,4,0,10,12,0,8,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step170583 : Forces 14 118 15 [1,6,14,9,0,4,0,10,12,0,8,3,2] [] Required := by
  refine priced 5 [(1,p 0xd94a49120e61a3148),(1,p 0x739c294a)] ?_
  decide +kernel

theorem step179128 : Forces 14 118 16 [1,6,0,9,14,4,0,10,12,0,8,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step179129 : Forces 14 118 16 [1,6,15,9,14,4,0,10,12,0,8,3,2] [] Required := by
  refine collision 0 3 7 9 22 ?_
  decide +kernel

theorem step184074 : Forces 14 118 17 [1,6,0,9,14,4,15,10,12,0,8,3,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step184075 : Forces 14 118 17 [1,6,16,9,14,4,15,10,12,0,8,3,2] [] Required := by
  refine collision 1 3 7 9 22 ?_
  decide +kernel

theorem step184076 : Forces 14 118 17 [1,6,0,9,14,4,15,10,12,16,8,3,2] [] Required := by
  refine collision 5 8 9 13 29 ?_
  decide +kernel

theorem step179130 : Forces 14 118 16 [1,6,0,9,14,4,15,10,12,0,8,3,2] [] Required := by
  refine splitGap ?_ step184074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184075⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184076⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179131 : Forces 14 118 16 [1,6,0,9,14,4,0,10,12,15,8,3,2] [] Required := by
  refine collision 3 5 9 11 23 ?_
  decide +kernel

theorem step170584 : Forces 14 118 15 [1,6,0,9,14,4,0,10,12,0,8,3,2] [] Required := by
  refine splitGap ?_ step179128 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179129⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179130⟩, True.intro⟩, True.intro⟩, step179131⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179132 : Forces 14 118 16 [1,6,0,9,0,4,14,10,12,0,8,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step179133 : Forces 14 118 16 [1,6,15,9,0,4,14,10,12,0,8,3,2] [] Required := by
  refine collision 0 3 7 9 22 ?_
  decide +kernel

theorem step179134 : Forces 14 118 16 [1,6,0,9,15,4,14,10,12,0,8,3,2] [] Required := by
  refine collision 3 5 6 8 24 ?_
  decide +kernel

theorem step179135 : Forces 14 118 16 [1,6,0,9,0,4,14,10,12,15,8,3,2] [] Required := by
  refine collision 5 8 9 13 28 ?_
  decide +kernel

theorem step170585 : Forces 14 118 15 [1,6,0,9,0,4,14,10,12,0,8,3,2] [] Required := by
  refine splitGap ?_ step179132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179133⟩, True.intro⟩, step179134⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179135⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170586 : Forces 14 118 15 [1,6,0,9,0,4,0,10,12,14,8,3,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step154550 : Forces 14 118 14 [1,6,0,9,0,4,0,10,12,0,8,3,2] [] Required := by
  refine splitGap ?_ step170582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170583⟩, True.intro⟩, step170584⟩, True.intro⟩, step170585⟩, True.intro⟩, True.intro⟩, step170586⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120891 : Forces 14 118 13 [1,6,0,9,0,4,0,10,12,0,8,3,2] [] Required := by
  refine advance 10 13 ?_ step154550
  decide +kernel

theorem step120892 : Forces 14 118 13 [1,6,0,9,0,4,0,10,0,12,8,3,2] [] Required := by
  refine priced 4 [(1,p 0xa92941120e61a314824318818c2)] ?_
  decide +kernel

theorem step73569 : Forces 14 118 12 [1,6,0,9,0,4,0,10,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step120887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120888⟩, True.intro⟩, step120889⟩, True.intro⟩, step120890⟩, True.intro⟩, step120891⟩, step120892⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38664 : Forces 14 118 11 [1,6,0,9,0,4,0,10,0,0,8,3,2] [] Required := by
  refine advance 10 12 ?_ step73569
  decide +kernel

theorem step120893 : Forces 14 118 13 [1,6,0,9,0,4,0,0,10,0,8,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step120894 : Forces 14 118 13 [1,6,12,9,0,4,0,0,10,0,8,3,2] [] Required := by
  refine priced 10001 [(1667,p 0x3652924d120e61a3148),(1666,p 0x14a5133c7398314a)] ?_
  decide +kernel

theorem step120895 : Forces 14 118 13 [1,6,0,9,12,4,0,0,10,0,8,3,2] [] Required := by
  refine priced 10002 [(1429,p 0xd96a49344839839ca24418820c2),(1428,p 0x14a5113c739818c6)] ?_
  decide +kernel

theorem step120896 : Forces 14 118 13 [1,6,0,9,0,4,12,0,10,0,8,3,2] [] Required := by
  refine priced 1 [(1,p 0x294a10840529418c6)] ?_
  decide +kernel

theorem step170587 : Forces 14 118 15 [1,6,0,9,0,4,0,12,10,0,8,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step170588 : Forces 14 118 15 [1,6,14,9,0,4,0,12,10,0,8,3,2] [] Required := by
  refine priced 5 [(1,p 0xd94a49120e61a3148),(1,p 0x739c294a)] ?_
  decide +kernel

theorem step179136 : Forces 14 118 16 [1,6,0,9,14,4,0,12,10,0,8,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step179137 : Forces 14 118 16 [1,6,15,9,14,4,0,12,10,0,8,3,2] [] Required := by
  refine collision 0 3 7 9 22 ?_
  decide +kernel

theorem step179138 : Forces 14 118 16 [1,6,0,9,14,4,15,12,10,0,8,3,2] [] Required := by
  refine collision 3 6 6 8 27 ?_
  decide +kernel

theorem step179139 : Forces 14 118 16 [1,6,0,9,14,4,0,12,10,15,8,3,2] [] Required := by
  refine collision 3 5 9 11 23 ?_
  decide +kernel

theorem step170589 : Forces 14 118 15 [1,6,0,9,14,4,0,12,10,0,8,3,2] [] Required := by
  refine splitGap ?_ step179136 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179137⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179138⟩, True.intro⟩, True.intro⟩, step179139⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179140 : Forces 14 118 16 [1,6,0,9,0,4,14,12,10,0,8,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step179141 : Forces 14 118 16 [1,6,15,9,0,4,14,12,10,0,8,3,2] [] Required := by
  refine collision 0 3 7 9 22 ?_
  decide +kernel

theorem step184077 : Forces 14 118 17 [1,6,0,9,15,4,14,12,10,0,8,3,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step184078 : Forces 14 118 17 [1,6,16,9,15,4,14,12,10,0,8,3,2] [] Required := by
  refine collision 1 3 7 9 22 ?_
  decide +kernel

theorem step184079 : Forces 14 118 17 [1,6,0,9,15,4,14,12,10,16,8,3,2] [] Required := by
  refine collision 3 5 9 11 24 ?_
  decide +kernel

theorem step179142 : Forces 14 118 16 [1,6,0,9,15,4,14,12,10,0,8,3,2] [] Required := by
  refine splitGap ?_ step184077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184078⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184079⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179143 : Forces 14 118 16 [1,6,0,9,0,4,14,12,10,15,8,3,2] [] Required := by
  refine collision 6 8 9 12 26 ?_
  decide +kernel

theorem step170590 : Forces 14 118 15 [1,6,0,9,0,4,14,12,10,0,8,3,2] [] Required := by
  refine splitGap ?_ step179140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179141⟩, True.intro⟩, step179142⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179143⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170591 : Forces 14 118 15 [1,6,0,9,0,4,0,12,10,14,8,3,2] [] Required := by
  refine collision 7 9 9 11 22 ?_
  decide +kernel

theorem step154551 : Forces 14 118 14 [1,6,0,9,0,4,0,12,10,0,8,3,2] [] Required := by
  refine splitGap ?_ step170587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170588⟩, True.intro⟩, step170589⟩, True.intro⟩, step170590⟩, True.intro⟩, True.intro⟩, step170591⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120897 : Forces 14 118 13 [1,6,0,9,0,4,0,12,10,0,8,3,2] [] Required := by
  refine advance 10 13 ?_ step154551
  decide +kernel

theorem step120898 : Forces 14 118 13 [1,6,0,9,0,4,0,0,10,12,8,3,2] [] Required := by
  refine priced 6 [(1,p 0x55320e61e314824418820c2)] ?_
  decide +kernel

theorem step73570 : Forces 14 118 12 [1,6,0,9,0,4,0,0,10,0,8,3,2] [] Required := by
  refine splitGap ?_ step120893 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120894⟩, True.intro⟩, step120895⟩, True.intro⟩, step120896⟩, step120897⟩, True.intro⟩, step120898⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38665 : Forces 14 118 11 [1,6,0,9,0,4,0,0,10,0,8,3,2] [] Required := by
  refine advance 10 12 ?_ step73570
  decide +kernel

theorem step38666 : Forces 14 118 11 [1,6,0,9,0,4,0,0,0,10,8,3,2] [] Required := by
  refine priced 10000 [(385,p 0x1b55120e61e394824418820c2),(384,p 0x1b55120e61e314824418820c2),(385,p 0x174d120e61e314824418820c2),(769,p 0x154d11ce61a314824318818c2),(769,p 0x4d13c7398294a)] ?_
  decide +kernel

theorem step20755 : Forces 14 118 10 [1,6,0,9,0,4,0,0,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step38660 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38661⟩, True.intro⟩, step38662⟩, True.intro⟩, step38663⟩, step38664⟩, step38665⟩, step38666⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20756 : Forces 14 118 10 [1,6,0,0,9,4,0,0,0,0,8,3,2] [] Required := by
  refine collision 4 6 10 13 13 ?_
  decide +kernel

theorem step20757 : Forces 14 118 10 [1,6,0,0,0,4,9,0,0,0,8,3,2] [] Required := by
  refine collision 5 7 10 13 13 ?_
  decide +kernel

theorem step38667 : Forces 14 118 11 [1,6,0,0,0,4,0,9,0,0,8,3,2] [10] Required := by
  refine priced 58 [(4,p 0x6db2d282a49cc44f34518828c2),(2,p 0x6d529282641cc3cd24418820c2),(2,p 0x55325282239cc3491c318818c2)] ?_
  decide +kernel

theorem step38668 : Forces 14 118 11 [1,6,10,0,0,4,0,9,0,0,8,3,2] [] Required := by
  refine priced 10002 [(1429,p 0x36a9294111ce61a58841842082102),(1904,p 0x2a99294111ce61a2108),(953,p 0x1525291a2108)] ?_
  decide +kernel

theorem step120899 : Forces 14 118 13 [1,6,0,10,0,4,0,9,0,0,8,3,2] [12] Required := by
  refine priced 58 [(4,p 0x36d96941524e622394834518828c2),(2,p 0x36a94941320e61e314824418820c2),(2,p 0xaa64a50447398314a1c318818c2)] ?_
  decide +kernel

theorem step120900 : Forces 14 118 13 [1,6,12,10,0,4,0,9,0,0,8,3,2] [] Required := by
  refine priced 10001 [(1765,p 0x36a92941120e61a3148),(588,p 0x2a99294111ce61a2948),(588,p 0xaa64a503c7398314a)] ?_
  decide +kernel

theorem step120901 : Forces 14 118 13 [1,6,0,10,12,4,0,9,0,0,8,3,2] [] Required := by
  refine priced 1 [(1,p 0xa92948739c18c6)] ?_
  decide +kernel

theorem step120902 : Forces 14 118 13 [1,6,0,10,0,4,12,9,0,0,8,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x6d525281e314824418820c2),(1666,p 0x5494a4294a)] ?_
  decide +kernel

theorem step170592 : Forces 14 118 15 [1,6,0,10,0,4,0,9,12,0,8,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step170593 : Forces 14 118 15 [1,6,14,10,0,4,0,9,12,0,8,3,2] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step179144 : Forces 14 118 16 [1,6,0,10,14,4,0,9,12,0,8,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step179145 : Forces 14 118 16 [1,6,15,10,14,4,0,9,12,0,8,3,2] [] Required := by
  refine collision 1 3 7 9 21 ?_
  decide +kernel

theorem step179146 : Forces 14 118 16 [1,6,0,10,14,4,15,9,12,0,8,3,2] [] Required := by
  refine collision 3 5 6 8 24 ?_
  decide +kernel

theorem step179147 : Forces 14 118 16 [1,6,0,10,14,4,0,9,12,15,8,3,2] [] Required := by
  refine collision 3 6 9 13 28 ?_
  decide +kernel

theorem step170594 : Forces 14 118 15 [1,6,0,10,14,4,0,9,12,0,8,3,2] [] Required := by
  refine splitGap ?_ step179144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179145⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179146⟩, True.intro⟩, True.intro⟩, step179147⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179148 : Forces 14 118 16 [1,6,0,10,0,4,14,9,12,0,8,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step179149 : Forces 14 118 16 [1,6,15,10,0,4,14,9,12,0,8,3,2] [] Required := by
  refine collision 1 3 7 9 21 ?_
  decide +kernel

theorem step184080 : Forces 14 118 17 [1,6,0,10,15,4,14,9,12,0,8,3,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step184081 : Forces 14 118 17 [1,6,16,10,15,4,14,9,12,0,8,3,2] [] Required := by
  refine collision 0 3 6 8 23 ?_
  decide +kernel

theorem step184082 : Forces 14 118 17 [1,6,0,10,15,4,14,9,12,16,8,3,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step179150 : Forces 14 118 16 [1,6,0,10,15,4,14,9,12,0,8,3,2] [] Required := by
  refine splitGap ?_ step184080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184081⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184082⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179151 : Forces 14 118 16 [1,6,0,10,0,4,14,9,12,15,8,3,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step170595 : Forces 14 118 15 [1,6,0,10,0,4,14,9,12,0,8,3,2] [] Required := by
  refine splitGap ?_ step179148 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179149⟩, True.intro⟩, step179150⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179151⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170596 : Forces 14 118 15 [1,6,0,10,0,4,0,9,12,14,8,3,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step154552 : Forces 14 118 14 [1,6,0,10,0,4,0,9,12,0,8,3,2] [] Required := by
  refine splitGap ?_ step170592 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170593⟩, True.intro⟩, step170594⟩, True.intro⟩, step170595⟩, True.intro⟩, True.intro⟩, step170596⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120903 : Forces 14 118 13 [1,6,0,10,0,4,0,9,12,0,8,3,2] [] Required := by
  refine advance 10 13 ?_ step154552
  decide +kernel

theorem step120904 : Forces 14 118 13 [1,6,0,10,0,4,0,9,0,12,8,3,2] [] Required := by
  refine priced 4 [(1,p 0xa92941120e61a314824318818c2)] ?_
  decide +kernel

theorem step73571 : Forces 14 118 12 [1,6,0,10,0,4,0,9,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step120899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120900⟩, True.intro⟩, step120901⟩, True.intro⟩, step120902⟩, True.intro⟩, step120903⟩, step120904⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38669 : Forces 14 118 11 [1,6,0,10,0,4,0,9,0,0,8,3,2] [] Required := by
  refine advance 10 12 ?_ step73571
  decide +kernel

theorem step38670 : Forces 14 118 11 [1,6,0,0,10,4,0,9,0,0,8,3,2] [] Required := by
  refine priced 1 [(1,p 0x2a4a521ce71218c6)] ?_
  decide +kernel

theorem step38671 : Forces 14 118 11 [1,6,0,0,0,4,10,9,0,0,8,3,2] [] Required := by
  refine priced 10001 [(571,p 0x36c94940949c4a4c44f24418820c2),(286,p 0x1b54a4a04a4e3cd24418820c2),(572,p 0x1b5494a04a4e3cd24318818c2),(857,p 0xaa64a503491c318818c2)] ?_
  decide +kernel

theorem step120905 : Forces 14 118 13 [1,6,0,0,0,4,0,9,10,0,8,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step120906 : Forces 14 118 13 [1,6,12,0,0,4,0,9,10,0,8,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step170597 : Forces 14 118 15 [1,6,0,12,0,4,0,9,10,0,8,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step179152 : Forces 14 118 16 [1,6,14,12,0,4,0,9,10,0,8,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a9273111ca40c51852882942),(2,p 0x1b294914a41320e61e3148),(2,p 0x5294447398314a)] ?_
  decide +kernel

theorem step179153 : Forces 14 118 16 [1,6,14,12,15,4,0,9,10,0,8,3,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step179154 : Forces 14 118 16 [1,6,14,12,0,4,15,9,10,0,8,3,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step179155 : Forces 14 118 16 [1,6,14,12,0,4,0,9,10,15,8,3,2] [] Required := by
  refine collision 2 4 9 12 26 ?_
  decide +kernel

theorem step170598 : Forces 14 118 15 [1,6,14,12,0,4,0,9,10,0,8,3,2] [] Required := by
  refine splitGap ?_ step179152 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179153⟩, True.intro⟩, step179154⟩, True.intro⟩, True.intro⟩, step179155⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179156 : Forces 14 118 16 [1,6,0,12,14,4,0,9,10,0,8,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step184083 : Forces 14 118 17 [1,6,15,12,14,4,0,9,10,0,8,3,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c8),(2,p 0x6ca52452904c839839ca),(2,p 0x294a2239cc)] ?_
  decide +kernel

theorem step184084 : Forces 14 118 17 [1,6,15,12,14,4,16,9,10,0,8,3,2] [] Required := by
  refine collision 0 4 4 7 34 ?_
  decide +kernel

theorem step184085 : Forces 14 118 17 [1,6,15,12,14,4,0,9,10,16,8,3,2] [] Required := by
  refine collision 2 4 9 12 27 ?_
  decide +kernel

theorem step179157 : Forces 14 118 16 [1,6,15,12,14,4,0,9,10,0,8,3,2] [] Required := by
  refine splitGap ?_ step184083 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184084⟩, True.intro⟩, True.intro⟩, step184085⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179158 : Forces 14 118 16 [1,6,0,12,14,4,15,9,10,0,8,3,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step179159 : Forces 14 118 16 [1,6,0,12,14,4,0,9,10,15,8,3,2] [] Required := by
  refine collision 3 5 9 12 26 ?_
  decide +kernel

theorem step170599 : Forces 14 118 15 [1,6,0,12,14,4,0,9,10,0,8,3,2] [] Required := by
  refine splitGap ?_ step179156 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179157⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179158⟩, True.intro⟩, True.intro⟩, step179159⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179160 : Forces 14 118 16 [1,6,0,12,0,4,14,9,10,0,8,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step179161 : Forces 14 118 16 [1,6,15,12,0,4,14,9,10,0,8,3,2] [] Required := by
  refine collision 1 4 6 9 33 ?_
  decide +kernel

theorem step179162 : Forces 14 118 16 [1,6,0,12,15,4,14,9,10,0,8,3,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step179163 : Forces 14 118 16 [1,6,0,12,0,4,14,9,10,15,8,3,2] [] Required := by
  refine collision 6 8 9 11 23 ?_
  decide +kernel

theorem step170600 : Forces 14 118 15 [1,6,0,12,0,4,14,9,10,0,8,3,2] [] Required := by
  refine splitGap ?_ step179160 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179161⟩, True.intro⟩, step179162⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179163⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170601 : Forces 14 118 15 [1,6,0,12,0,4,0,9,10,14,8,3,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step154553 : Forces 14 118 14 [1,6,0,12,0,4,0,9,10,0,8,3,2] [] Required := by
  refine splitGap ?_ step170597 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170598⟩, True.intro⟩, step170599⟩, True.intro⟩, step170600⟩, True.intro⟩, True.intro⟩, step170601⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120907 : Forces 14 118 13 [1,6,0,12,0,4,0,9,10,0,8,3,2] [] Required := by
  refine advance 10 13 ?_ step154553
  decide +kernel

theorem step120908 : Forces 14 118 13 [1,6,0,0,12,4,0,9,10,0,8,3,2] [] Required := by
  refine priced 2 [(1,p 0x14a50f1ce61218c6),(1,p 0x294a1218c6)] ?_
  decide +kernel

theorem step120909 : Forces 14 118 13 [1,6,0,0,0,4,12,9,10,0,8,3,2] [] Required := by
  refine priced 10004 [(385,p 0x6cd524629044d24418820c2),(1923,p 0x5a943491c318818c2),(1923,p 0xa52869218c6)] ?_
  decide +kernel

theorem step120910 : Forces 14 118 13 [1,6,0,0,0,4,0,9,10,12,8,3,2] [] Required := by
  refine priced 58 [(4,p 0x2a49cc44f34518828c2),(2,p 0x2641cc3cd24418820c2),(2,p 0x2239cc3491c318818c2)] ?_
  decide +kernel

theorem step73572 : Forces 14 118 12 [1,6,0,0,0,4,0,9,10,0,8,3,2] [] Required := by
  refine splitGap ?_ step120905 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120906⟩, step120907⟩, step120908⟩, True.intro⟩, step120909⟩, True.intro⟩, True.intro⟩, step120910⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38672 : Forces 14 118 11 [1,6,0,0,0,4,0,9,10,0,8,3,2] [] Required := by
  refine advance 10 12 ?_ step73572
  decide +kernel

theorem step38673 : Forces 14 118 11 [1,6,0,0,0,4,0,9,0,10,8,3,2] [] Required := by
  refine priced 10001 [(556,p 0x1729282641cc3cd24418820c2),(555,p 0x1729282241cc3cd24318818c2),(556,p 0x1529282241cc3cd24318818c2),(555,p 0x1525281e39cc34b24318818c2)] ?_
  decide +kernel

theorem step20758 : Forces 14 118 10 [1,6,0,0,0,4,0,9,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step38667 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38668⟩, step38669⟩, step38670⟩, True.intro⟩, step38671⟩, True.intro⟩, step38672⟩, step38673⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38674 : Forces 14 118 11 [1,6,0,0,0,4,0,0,9,0,8,3,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524baa49cc44f34518828c2),(2,p 0x6ca524aa641cc3cd24418820c2),(2,p 0xa5289a239cc3491c318818c2)] ?_
  decide +kernel

theorem step38675 : Forces 14 118 11 [1,6,10,0,0,4,0,0,9,0,8,3,2] [] Required := by
  refine priced 9999 [(769,p 0x366a9255320e61e68841842082102),(769,p 0x14a5133c73986922106),(1539,p 0x14a5113c73986922106),(769,p 0x14a5111ce71a2108)] ?_
  decide +kernel

theorem step120911 : Forces 14 118 13 [1,6,0,10,0,4,0,0,9,0,8,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366a925d524e622394834518828c2),(2,p 0x36529255320e61e314824418820c2),(2,p 0x14a513447398314a1c318818c2)] ?_
  decide +kernel

theorem step120912 : Forces 14 118 13 [1,6,12,10,0,4,0,0,9,0,8,3,2] [] Required := by
  refine priced 8 [(1,p 0x365a924d120e61a3148),(2,p 0x14a5113c7398314a)] ?_
  decide +kernel

theorem step120913 : Forces 14 118 13 [1,6,0,10,12,4,0,0,9,0,8,3,2] [] Required := by
  refine priced 1 [(1,p 0x529444739c18c6)] ?_
  decide +kernel

theorem step120914 : Forces 14 118 13 [1,6,0,10,0,4,12,0,9,0,8,3,2] [] Required := by
  refine priced 10002 [(1429,p 0x1b2d49264a0e21061e314824418820c2),(1428,p 0x294a10840629418c6)] ?_
  decide +kernel

theorem step170602 : Forces 14 118 15 [1,6,0,10,0,4,0,12,9,0,8,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step170603 : Forces 14 118 15 [1,6,14,10,0,4,0,12,9,0,8,3,2] [] Required := by
  refine collision 0 3 7 9 21 ?_
  decide +kernel

theorem step179164 : Forces 14 118 16 [1,6,0,10,14,4,0,12,9,0,8,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step179165 : Forces 14 118 16 [1,6,15,10,14,4,0,12,9,0,8,3,2] [] Required := by
  refine collision 1 3 7 9 21 ?_
  decide +kernel

theorem step184086 : Forces 14 118 17 [1,6,0,10,14,4,15,12,9,0,8,3,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step184087 : Forces 14 118 17 [1,6,16,10,14,4,15,12,9,0,8,3,2] [] Required := by
  refine collision 2 5 5 9 40 ?_
  decide +kernel

theorem step184088 : Forces 14 118 17 [1,6,0,10,14,4,15,12,9,16,8,3,2] [] Required := by
  refine collision 6 8 9 12 27 ?_
  decide +kernel

theorem step179166 : Forces 14 118 16 [1,6,0,10,14,4,15,12,9,0,8,3,2] [] Required := by
  refine splitGap ?_ step184086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184087⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184088⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179167 : Forces 14 118 16 [1,6,0,10,14,4,0,12,9,15,8,3,2] [] Required := by
  refine collision 3 6 9 13 28 ?_
  decide +kernel

theorem step170604 : Forces 14 118 15 [1,6,0,10,14,4,0,12,9,0,8,3,2] [] Required := by
  refine splitGap ?_ step179164 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179165⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179166⟩, True.intro⟩, True.intro⟩, step179167⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179168 : Forces 14 118 16 [1,6,0,10,0,4,14,12,9,0,8,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step179169 : Forces 14 118 16 [1,6,15,10,0,4,14,12,9,0,8,3,2] [] Required := by
  refine collision 1 3 7 9 21 ?_
  decide +kernel

theorem step184089 : Forces 14 118 17 [1,6,0,10,15,4,14,12,9,0,8,3,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step184090 : Forces 14 118 17 [1,6,16,10,15,4,14,12,9,0,8,3,2] [] Required := by
  refine collision 2 4 6 8 26 ?_
  decide +kernel

theorem step184091 : Forces 14 118 17 [1,6,0,10,15,4,14,12,9,16,8,3,2] [] Required := by
  refine collision 3 6 9 13 29 ?_
  decide +kernel

theorem step179170 : Forces 14 118 16 [1,6,0,10,15,4,14,12,9,0,8,3,2] [] Required := by
  refine splitGap ?_ step184089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step184090⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184091⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179171 : Forces 14 118 16 [1,6,0,10,0,4,14,12,9,15,8,3,2] [] Required := by
  refine collision 6 8 9 12 26 ?_
  decide +kernel

theorem step170605 : Forces 14 118 15 [1,6,0,10,0,4,14,12,9,0,8,3,2] [] Required := by
  refine splitGap ?_ step179168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179169⟩, True.intro⟩, step179170⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179171⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170606 : Forces 14 118 15 [1,6,0,10,0,4,0,12,9,14,8,3,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step154554 : Forces 14 118 14 [1,6,0,10,0,4,0,12,9,0,8,3,2] [] Required := by
  refine splitGap ?_ step170602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170603⟩, True.intro⟩, step170604⟩, True.intro⟩, step170605⟩, True.intro⟩, True.intro⟩, step170606⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120915 : Forces 14 118 13 [1,6,0,10,0,4,0,12,9,0,8,3,2] [] Required := by
  refine advance 10 13 ?_ step154554
  decide +kernel

theorem step120916 : Forces 14 118 13 [1,6,0,10,0,4,0,0,9,12,8,3,2] [] Required := by
  refine priced 10002 [(31,p 0x5d528e622394834518828c2),(550,p 0x5d524e622394834518828c2),(31,p 0x55524e62231482c418820c2),(137,p 0x55320e61e31482c418820c2),(352,p 0x55320e61e314824418820c2),(107,p 0x55120e61e294824318818c2),(31,p 0x113c7398294a1c318818c2),(351,p 0x88e738529418c6),(31,p 0x842018c6)] ?_
  decide +kernel

theorem step73573 : Forces 14 118 12 [1,6,0,10,0,4,0,0,9,0,8,3,2] [] Required := by
  refine splitGap ?_ step120911 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120912⟩, True.intro⟩, step120913⟩, True.intro⟩, step120914⟩, step120915⟩, True.intro⟩, step120916⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38676 : Forces 14 118 11 [1,6,0,10,0,4,0,0,9,0,8,3,2] [] Required := by
  refine advance 10 12 ?_ step73573
  decide +kernel

theorem step38677 : Forces 14 118 11 [1,6,0,0,10,4,0,0,9,0,8,3,2] [] Required := by
  refine priced 2 [(1,p 0x529444f1ce61218c6),(1,p 0x529421081218c6)] ?_
  decide +kernel

theorem step38678 : Forces 14 118 11 [1,6,0,0,0,4,10,0,9,0,8,3,2] [] Required := by
  refine priced 10002 [(1429,p 0x365a924c941c420c3cd24418820c2),(1428,p 0x14a50842069218c6)] ?_
  decide +kernel

theorem step120917 : Forces 14 118 13 [1,6,0,0,0,4,0,10,9,0,8,3,2] [12] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step120918 : Forces 14 118 13 [1,6,12,0,0,4,0,10,9,0,8,3,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step170607 : Forces 14 118 15 [1,6,0,12,0,4,0,10,9,0,8,3,2] [14] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step170608 : Forces 14 118 15 [1,6,14,12,0,4,0,10,9,0,8,3,2] [] Required := by
  refine priced 11 [(1,p 0x1b354914a41324e61e3148),(2,p 0x52943c7398314a)] ?_
  decide +kernel

theorem step179172 : Forces 14 118 16 [1,6,0,12,14,4,0,10,9,0,8,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c834518828c2),(2,p 0x6ca52452904c839839ca24418820c2),(2,p 0x294a2239cc1c318818c2)] ?_
  decide +kernel

theorem step184092 : Forces 14 118 17 [1,6,15,12,14,4,0,10,9,0,8,3,2] [16] Required := by
  refine priced 58 [(4,p 0xd9aa48b520a92730839439c8),(2,p 0x6ca52452904c839839ca),(2,p 0x294a2239cc)] ?_
  decide +kernel

theorem step184093 : Forces 14 118 17 [1,6,15,12,14,4,16,10,9,0,8,3,2] [] Required := by
  refine collision 3 5 6 8 26 ?_
  decide +kernel

theorem step184094 : Forces 14 118 17 [1,6,15,12,14,4,0,10,9,16,8,3,2] [] Required := by
  refine collision 2 4 9 12 27 ?_
  decide +kernel

theorem step179173 : Forces 14 118 16 [1,6,15,12,14,4,0,10,9,0,8,3,2] [] Required := by
  refine splitGap ?_ step184092 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step184093⟩, True.intro⟩, True.intro⟩, step184094⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179174 : Forces 14 118 16 [1,6,0,12,14,4,15,10,9,0,8,3,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step179175 : Forces 14 118 16 [1,6,0,12,14,4,0,10,9,15,8,3,2] [] Required := by
  refine collision 3 5 9 12 26 ?_
  decide +kernel

theorem step170609 : Forces 14 118 15 [1,6,0,12,14,4,0,10,9,0,8,3,2] [] Required := by
  refine splitGap ?_ step179172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179173⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179174⟩, True.intro⟩, True.intro⟩, step179175⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170610 : Forces 14 118 15 [1,6,0,12,0,4,14,10,9,0,8,3,2] [] Required := by
  refine priced 9999 [(769,p 0x366a9229481e314824418820c2),(1154,p 0xa528314a1c318818c2),(1923,p 0x14a50629418c6)] ?_
  decide +kernel

theorem step170611 : Forces 14 118 15 [1,6,0,12,0,4,0,10,9,14,8,3,2] [] Required := by
  refine priced 10002 [(31,p 0x1528e622394834518828c2),(550,p 0x1524e622394834518828c2),(31,p 0x1524e62231482c418820c2),(137,p 0x1320e61e31482c418820c2),(352,p 0x1320e61e314824418820c2),(107,p 0x1120e61e294824318818c2),(31,p 0x3c7398294a1c318818c2),(351,p 0xe738529418c6),(31,p 0x18c6)] ?_
  decide +kernel

theorem step154555 : Forces 14 118 14 [1,6,0,12,0,4,0,10,9,0,8,3,2] [] Required := by
  refine splitGap ?_ step170607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170608⟩, True.intro⟩, step170609⟩, True.intro⟩, step170610⟩, True.intro⟩, True.intro⟩, step170611⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step120919 : Forces 14 118 13 [1,6,0,12,0,4,0,10,9,0,8,3,2] [] Required := by
  refine advance 10 13 ?_ step154555
  decide +kernel

theorem step120920 : Forces 14 118 13 [1,6,0,0,12,4,0,10,9,0,8,3,2] [] Required := by
  refine priced 2 [(1,p 0x14a50f1ce61218c6),(1,p 0x294a1218c6)] ?_
  decide +kernel

theorem step120921 : Forces 14 118 13 [1,6,0,0,0,4,12,10,9,0,8,3,2] [] Required := by
  refine priced 10004 [(385,p 0x6cd524629044d24418820c2),(1923,p 0x5a943491c318818c2),(1923,p 0xa52869218c6)] ?_
  decide +kernel

theorem step120922 : Forces 14 118 13 [1,6,0,0,0,4,0,10,9,12,8,3,2] [] Required := by
  refine priced 58 [(4,p 0x2a49cc44f34518828c2),(2,p 0x2641cc3cd24418820c2),(2,p 0x2239cc3491c318818c2)] ?_
  decide +kernel

theorem step73574 : Forces 14 118 12 [1,6,0,0,0,4,0,10,9,0,8,3,2] [] Required := by
  refine splitGap ?_ step120917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step120918⟩, step120919⟩, step120920⟩, True.intro⟩, step120921⟩, True.intro⟩, True.intro⟩, step120922⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38679 : Forces 14 118 11 [1,6,0,0,0,4,0,10,9,0,8,3,2] [] Required := by
  refine advance 10 12 ?_ step73574
  decide +kernel

theorem step38680 : Forces 14 118 11 [1,6,0,0,0,4,0,0,9,10,8,3,2] [] Required := by
  refine priced 58 [(4,p 0xbaa49cc44f34518828c2),(2,p 0xaa641cc3cd24418820c2),(2,p 0x9a239cc3491c318818c2)] ?_
  decide +kernel

theorem step20759 : Forces 14 118 10 [1,6,0,0,0,4,0,0,9,0,8,3,2] [] Required := by
  refine splitGap ?_ step38674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step38675⟩, step38676⟩, step38677⟩, True.intro⟩, step38678⟩, step38679⟩, True.intro⟩, step38680⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20760 : Forces 14 118 10 [1,6,0,0,0,4,0,0,0,9,8,3,2] [] Required := by
  refine priced 10001 [(476,p 0x36aa241cc3cd24418820c2),(953,p 0x2e9a241cc3cd24318818c2),(476,p 0x2e9a239cc34d24318818c2),(476,p 0x269a239cc3491c318818c2)] ?_
  decide +kernel

theorem step11035 : Forces 14 118 9 [1,6,0,0,0,4,0,0,0,0,8,3,2] [] Required := by
  refine splitGap ?_ step20753 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20754⟩, step20755⟩, step20756⟩, True.intro⟩, step20757⟩, step20758⟩, step20759⟩, step20760⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4701 : Forces 14 118 8 [1,0,6,0,0,4,0,0,0,0,0,3,2] [7] Required := by
  refine priced 58 [(4,p 0x36db6baa49cc44f1883162882),(2,p 0x36daaaa641cc3cd1083122082),(2,p 0xdaa9a688e730d10840e1882),(3,p 0xa1082)] ?_
  decide +kernel

theorem step20761 : Forces 14 118 10 [1,7,6,0,0,4,0,0,0,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db5d524e62278c41852082902),(2,p 0x1b6d555320e61e68841842082102),(2,p 0x1b5534d11ce61a2108)] ?_
  decide +kernel

theorem step20762 : Forces 14 118 10 [1,7,6,9,0,4,0,0,0,0,0,3,2] [] Required := by
  refine priced 25 [(1,p 0xdb6daaa9273111ca40c51862883142),(3,p 0x1b5d54d120e61a2948),(1,p 0x1b5d54d11ce61a2948),(1,p 0xaa64210),(2,p 0x2a4a52)] ?_
  decide +kernel

theorem step20763 : Forces 14 118 10 [1,7,6,0,9,4,0,0,0,0,0,3,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step20764 : Forces 14 118 10 [1,7,6,0,0,4,9,0,0,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

end Pure14L118
