import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step28401 : Forces 13 101 9 [1,0,0,6,0,5,0,2,0,0,4,3] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc4472905962882),(1,p 0x65925282641cc3c62904922082),(1,p 0x65325282239cc34529038e1882)] ?_
  decide +kernel

theorem step113469 : Forces 13 101 11 [1,8,0,6,0,5,0,2,0,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step181208 : Forces 13 101 12 [1,8,10,6,0,5,0,2,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step181209 : Forces 13 101 12 [1,8,10,6,11,5,0,2,0,0,4,3] [] Required := by
  refine collision 2 4 4 6 16 ?_
  decide +kernel

theorem step181210 : Forces 13 101 12 [1,8,10,6,0,5,11,2,0,0,4,3] [] Required := by
  refine collision 1 3 5 8 18 ?_
  decide +kernel

theorem step269052 : Forces 13 101 13 [1,8,10,6,0,5,0,2,11,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step269053 : Forces 13 101 13 [1,8,10,6,12,5,0,2,11,0,4,3] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step269054 : Forces 13 101 13 [1,8,10,6,0,5,12,2,11,0,4,3] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step269055 : Forces 13 101 13 [1,8,10,6,0,5,0,2,11,12,4,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step181211 : Forces 13 101 12 [1,8,10,6,0,5,0,2,11,0,4,3] [] Required := by
  refine splitGap ?_ step269052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269053⟩, True.intro⟩, step269054⟩, True.intro⟩, True.intro⟩, step269055⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181212 : Forces 13 101 12 [1,8,10,6,0,5,0,2,0,11,4,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step113470 : Forces 13 101 11 [1,8,10,6,0,5,0,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step181208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181209⟩, True.intro⟩, step181210⟩, True.intro⟩, step181211⟩, step181212⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113471 : Forces 13 101 11 [1,8,0,6,10,5,0,2,0,0,4,3] [] Required := by
  refine priced 12 [(1,p 0x1964c4a0b92730839441c834618830c2)] ?_
  decide +kernel

theorem step181213 : Forces 13 101 12 [1,8,0,6,0,5,10,2,0,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step181214 : Forces 13 101 12 [1,8,11,6,0,5,10,2,0,0,4,3] [] Required := by
  refine collision 2 4 5 8 17 ?_
  decide +kernel

theorem step181215 : Forces 13 101 12 [1,8,0,6,11,5,10,2,0,0,4,3] [] Required := by
  refine collision 3 5 5 8 17 ?_
  decide +kernel

theorem step181216 : Forces 13 101 12 [1,8,0,6,0,5,10,2,11,0,4,3] [] Required := by
  refine priced 9997 [(714,p 0x64c52462902d4722414834518828c2),(357,p 0x325a9229481a314824418820c2),(715,p 0x18c6)] ?_
  decide +kernel

theorem step181217 : Forces 13 101 12 [1,8,0,6,0,5,10,2,0,11,4,3] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step113472 : Forces 13 101 11 [1,8,0,6,0,5,10,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step181213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181214⟩, True.intro⟩, step181215⟩, True.intro⟩, True.intro⟩, True.intro⟩, step181216⟩, step181217⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113473 : Forces 13 101 11 [1,8,0,6,0,5,0,2,10,0,4,3] [] Required := by
  refine priced 10004 [(385,p 0x19314918a41524e622414834518828c2),(577,p 0x19314918a41324e622314834418820c2),(192,p 0x19294914a41324e61a314824418820c2)] ?_
  decide +kernel

theorem step181218 : Forces 13 101 12 [1,8,0,6,0,5,0,2,0,10,4,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step181219 : Forces 13 101 12 [1,8,11,6,0,5,0,2,0,10,4,3] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step181220 : Forces 13 101 12 [1,8,0,6,11,5,0,2,0,10,4,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step269056 : Forces 13 101 13 [1,8,0,6,0,5,11,2,0,10,4,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step269057 : Forces 13 101 13 [1,8,12,6,0,5,11,2,0,10,4,3] [] Required := by
  refine collision 2 4 5 8 18 ?_
  decide +kernel

theorem step269058 : Forces 13 101 13 [1,8,0,6,12,5,11,2,0,10,4,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step269059 : Forces 13 101 13 [1,8,0,6,0,5,11,2,12,10,4,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step181221 : Forces 13 101 12 [1,8,0,6,0,5,11,2,0,10,4,3] [] Required := by
  refine splitGap ?_ step269056 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269057⟩, True.intro⟩, step269058⟩, True.intro⟩, True.intro⟩, True.intro⟩, step269059⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181222 : Forces 13 101 12 [1,8,0,6,0,5,0,2,11,10,4,3] [] Required := by
  refine priced 10002 [(471,p 0x1724e622414834518828c2),(117,p 0x1320e61e39482c518820c2),(118,p 0x1320e61e39482c418820c2),(118,p 0x1320e61e314824418820c2),(117,p 0x1120e61e314824418820c2),(353,p 0x1120e61a314824418820c2)] ?_
  decide +kernel

theorem step113474 : Forces 13 101 11 [1,8,0,6,0,5,0,2,0,10,4,3] [] Required := by
  refine splitGap ?_ step181218 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181219⟩, True.intro⟩, step181220⟩, True.intro⟩, step181221⟩, True.intro⟩, step181222⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60842 : Forces 13 101 10 [1,8,0,6,0,5,0,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step113469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113470⟩, True.intro⟩, step113471⟩, True.intro⟩, step113472⟩, True.intro⟩, step113473⟩, step113474⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28402 : Forces 13 101 9 [1,8,0,6,0,5,0,2,0,0,4,3] [] Required := by
  refine advance 0 2 ?_ step60842
  decide +kernel

theorem step60843 : Forces 13 101 10 [1,0,8,6,0,5,0,2,0,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e622394814a3162882),(1,p 0x196494a0990730f18a4122082),(1,p 0x194c94a088e730d14a40e1882)] ?_
  decide +kernel

theorem step60844 : Forces 13 101 10 [1,9,8,6,0,5,0,2,0,0,4,3] [] Required := by
  refine priced 10000 [(417,p 0x1964c4a0992731118a40c51852882942),(416,p 0x65931282649cc4462903146),(834,p 0x32992941120e61a2948)] ?_
  decide +kernel

theorem step60845 : Forces 13 101 10 [1,0,8,6,9,5,0,2,0,0,4,3] [] Required := by
  refine collision 2 4 4 6 14 ?_
  decide +kernel

theorem step60846 : Forces 13 101 10 [1,0,8,6,0,5,9,2,0,0,4,3] [] Required := by
  refine collision 2 4 5 7 14 ?_
  decide +kernel

theorem step60847 : Forces 13 101 10 [1,0,8,6,0,5,0,2,9,0,4,3] [] Required := by
  refine priced 10002 [(128,p 0x19314918a41930e626494820a31a3082),(257,p 0x19314918a41324e622394818a3162882),(384,p 0x19314918a41324e622314818a3122082),(257,p 0x19314918a41324e622314814a3122082)] ?_
  decide +kernel

theorem step60848 : Forces 13 101 10 [1,0,8,6,0,5,0,2,0,9,4,3] [] Required := by
  refine priced 10000 [(263,p 0xc98941324e622314818a3122082),(526,p 0xc98941320e622314818a3122082),(527,p 0x5494a0890730d18a4122082),(526,p 0x4c94a0890730d14a40e1882)] ?_
  decide +kernel

theorem step28403 : Forces 13 101 9 [1,0,8,6,0,5,0,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step60843 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step60844⟩, True.intro⟩, True.intro⟩, step60845⟩, True.intro⟩, step60846⟩, True.intro⟩, step60847⟩, step60848⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28404 : Forces 13 101 9 [1,0,0,6,8,5,0,2,0,0,4,3] [] Required := by
  refine priced 10000 [(118,p 0x32c98941524e610728839069a3082),(706,p 0x32c98941524e61072883906962882),(117,p 0x32c98941120e61072883906962882),(353,p 0xb52838a1082)] ?_
  decide +kernel

theorem step28405 : Forces 13 101 9 [1,0,0,6,0,5,8,2,0,0,4,3] [] Required := by
  refine priced 9998 [(526,p 0x32c98940c49c624c4c829089a3082),(263,p 0xca64a5034529048e1882),(264,p 0x32992940529448e1882),(526,p 0xa52838a1082),(789,p 0xa1082)] ?_
  decide +kernel

theorem step28406 : Forces 13 101 9 [1,0,0,6,0,5,0,2,8,0,4,3] [] Required := by
  refine priced 9 [(1,p 0x32629231482649cc4472906922082)] ?_
  decide +kernel

theorem step60849 : Forces 13 101 10 [1,0,0,6,0,5,0,2,0,8,4,3] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step181223 : Forces 13 101 12 [1,9,0,6,0,5,0,2,0,8,4,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step181224 : Forces 13 101 12 [1,9,11,6,0,5,0,2,0,8,4,3] [] Required := by
  refine priced 4 [(1,p 0xa94941120e61a3148)] ?_
  decide +kernel

theorem step181225 : Forces 13 101 12 [1,9,0,6,11,5,0,2,0,8,4,3] [] Required := by
  refine priced 42 [(1,p 0x64c4a0a92730839441c834618830c2),(2,p 0x64c4a0a92730839441c834518828c2),(1,p 0x64c4a0990730839441c834518828c2)] ?_
  decide +kernel

theorem step408670 : Forces 13 101 15 [1,9,0,6,0,5,11,2,0,8,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step449398 : Forces 13 101 18 [1,9,14,6,0,5,11,2,0,8,4,3] [17] Required := by
  refine priced 18 [(1,p 0x32625025271293111ca40a51852882942),(1,p 0x324a5025271e3148),(1,p 0x1325281a2948)] ?_
  decide +kernel

theorem step449399 : Forces 13 101 18 [1,9,14,6,17,5,11,2,0,8,4,3] [] Required := by
  refine collision 1 3 3 5 23 ?_
  decide +kernel

theorem step449400 : Forces 13 101 18 [1,9,14,6,0,5,11,2,17,8,4,3] [] Required := by
  refine collision 1 4 8 11 29 ?_
  decide +kernel

theorem step445161 : Forces 13 101 17 [1,9,14,6,0,5,11,2,0,8,4,3] [] Required := by
  refine splitGap ?_ step449398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449399⟩, True.intro⟩, True.intro⟩, True.intro⟩, step449400⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step434104 : Forces 13 101 16 [1,9,14,6,0,5,11,2,0,8,4,3] [] Required := by
  refine advance 5 7 ?_ step445161
  decide +kernel

theorem step408671 : Forces 13 101 15 [1,9,14,6,0,5,11,2,0,8,4,3] [] Required := by
  refine advance 9 12 ?_ step434104
  decide +kernel

theorem step408672 : Forces 13 101 15 [1,9,0,6,14,5,11,2,0,8,4,3] [] Required := by
  refine priced 9997 [(833,p 0xc98940a49c524c34518828c2),(1667,p 0x18c6)] ?_
  decide +kernel

theorem step408673 : Forces 13 101 15 [1,9,0,6,0,5,11,2,14,8,4,3] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step358491 : Forces 13 101 14 [1,9,0,6,0,5,11,2,0,8,4,3] [] Required := by
  refine splitGap ?_ step408670 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408671⟩, True.intro⟩, step408672⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408673⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269060 : Forces 13 101 13 [1,9,0,6,0,5,11,2,0,8,4,3] [] Required := by
  refine advance 6 8 ?_ step358491
  decide +kernel

theorem step181226 : Forces 13 101 12 [1,9,0,6,0,5,11,2,0,8,4,3] [] Required := by
  refine advance 9 11 ?_ step269060
  decide +kernel

theorem step181227 : Forces 13 101 12 [1,9,0,6,0,5,0,2,11,8,4,3] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step113475 : Forces 13 101 11 [1,9,0,6,0,5,0,2,0,8,4,3] [] Required := by
  refine splitGap ?_ step181223 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181224⟩, True.intro⟩, step181225⟩, True.intro⟩, step181226⟩, True.intro⟩, step181227⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60850 : Forces 13 101 10 [1,9,0,6,0,5,0,2,0,8,4,3] [] Required := by
  refine advance 0 2 ?_ step113475
  decide +kernel

theorem step60851 : Forces 13 101 10 [1,0,9,6,0,5,0,2,0,8,4,3] [] Required := by
  refine collision 2 4 9 12 15 ?_
  decide +kernel

theorem step60852 : Forces 13 101 10 [1,0,0,6,9,5,0,2,0,8,4,3] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step60853 : Forces 13 101 10 [1,0,0,6,0,5,9,2,0,8,4,3] [] Required := by
  refine priced 20 [(1,p 0xc98940c49c624c4c829089a3082),(3,p 0x12948529448a1082)] ?_
  decide +kernel

theorem step60854 : Forces 13 101 10 [1,0,0,6,0,5,0,2,9,8,4,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step28407 : Forces 13 101 9 [1,0,0,6,0,5,0,2,0,8,4,3] [] Required := by
  refine splitGap ?_ step60849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step60850⟩, step60851⟩, True.intro⟩, step60852⟩, True.intro⟩, step60853⟩, True.intro⟩, step60854⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13004 : Forces 13 101 8 [1,0,0,6,0,5,0,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step28401 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step28402⟩, step28403⟩, True.intro⟩, step28404⟩, True.intro⟩, step28405⟩, True.intro⟩, step28406⟩, step28407⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6003 : Forces 13 101 7 [1,0,0,6,0,5,0,2,0,0,4,3] [] Required := by
  refine advance 10 12 ?_ step13004
  decide +kernel

theorem step28408 : Forces 13 101 9 [1,0,0,0,6,5,0,2,0,0,4,3] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc20e51e5962882),(1,p 0x65925282641cc1ce51a4922082),(1,p 0x3299294111ce61638e1882)] ?_
  decide +kernel

theorem step113476 : Forces 13 101 11 [1,8,0,0,6,5,0,2,0,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step269061 : Forces 13 101 13 [1,8,10,0,6,5,0,2,0,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step269062 : Forces 13 101 13 [1,8,10,12,6,5,0,2,0,0,4,3] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step269063 : Forces 13 101 13 [1,8,10,0,6,5,12,2,0,0,4,3] [] Required := by
  refine collision 0 3 5 8 19 ?_
  decide +kernel

theorem step269064 : Forces 13 101 13 [1,8,10,0,6,5,0,2,12,0,4,3] [] Required := by
  refine priced 10000 [(741,p 0xc98a48c520992730939468c41852082902),(370,p 0xc98a48c520992730939468a41842082102)] ?_
  decide +kernel

theorem step269065 : Forces 13 101 13 [1,8,10,0,6,5,0,2,0,12,4,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step181228 : Forces 13 101 12 [1,8,10,0,6,5,0,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step269061 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step269062⟩, True.intro⟩, True.intro⟩, step269063⟩, True.intro⟩, step269064⟩, step269065⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113477 : Forces 13 101 11 [1,8,10,0,6,5,0,2,0,0,4,3] [] Required := by
  refine advance 4 6 ?_ step181228
  decide +kernel

theorem step113478 : Forces 13 101 11 [1,8,0,10,6,5,0,2,0,0,4,3] [] Required := by
  refine priced 12 [(1,p 0x1964c4a0b92730839441c834618830c2)] ?_
  decide +kernel

theorem step113479 : Forces 13 101 11 [1,8,0,0,6,5,10,2,0,0,4,3] [] Required := by
  refine priced 9994 [(169,p 0x1964c4a0624e312614929344818840c2),(339,p 0x1964c4a05a4e252612929134518828c2),(1187,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step113480 : Forces 13 101 11 [1,8,0,0,6,5,0,2,10,0,4,3] [] Required := by
  refine priced 9997 [(357,p 0x19314918a41524e612729134618830c2),(714,p 0x19314918a41324e610728d2c418820c2),(715,p 0x18c6)] ?_
  decide +kernel

theorem step269066 : Forces 13 101 13 [1,8,0,0,6,5,0,2,0,10,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step358492 : Forces 13 101 14 [1,8,12,0,6,5,0,2,0,10,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step358493 : Forces 13 101 14 [1,8,12,13,6,5,0,2,0,10,4,3] [] Required := by
  refine priced 10 [(1,p 0x64c4a0992730839441c8)] ?_
  decide +kernel

theorem step358494 : Forces 13 101 14 [1,8,12,0,6,5,13,2,0,10,4,3] [] Required := by
  refine collision 1 3 5 8 20 ?_
  decide +kernel

theorem step358495 : Forces 13 101 14 [1,8,12,0,6,5,0,2,13,10,4,3] [] Required := by
  refine priced 8 [(1,p 0x992730839468c41842082102)] ?_
  decide +kernel

theorem step269067 : Forces 13 101 13 [1,8,12,0,6,5,0,2,0,10,4,3] [] Required := by
  refine splitGap ?_ step358492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step358493⟩, True.intro⟩, True.intro⟩, step358494⟩, True.intro⟩, step358495⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269068 : Forces 13 101 13 [1,8,0,12,6,5,0,2,0,10,4,3] [] Required := by
  refine priced 12 [(1,p 0x64c4a0a92730939441c834618830c2)] ?_
  decide +kernel

theorem step269069 : Forces 13 101 13 [1,8,0,0,6,5,12,2,0,10,4,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step269070 : Forces 13 101 13 [1,8,0,0,6,5,0,2,12,10,4,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step181229 : Forces 13 101 12 [1,8,0,0,6,5,0,2,0,10,4,3] [] Required := by
  refine splitGap ?_ step269066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269067⟩, step269068⟩, True.intro⟩, True.intro⟩, step269069⟩, True.intro⟩, step269070⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113481 : Forces 13 101 11 [1,8,0,0,6,5,0,2,0,10,4,3] [] Required := by
  refine advance 4 6 ?_ step181229
  decide +kernel

theorem step60855 : Forces 13 101 10 [1,8,0,0,6,5,0,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step113476 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step113477⟩, step113478⟩, True.intro⟩, True.intro⟩, step113479⟩, True.intro⟩, step113480⟩, step113481⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28409 : Forces 13 101 9 [1,8,0,0,6,5,0,2,0,0,4,3] [] Required := by
  refine advance 0 2 ?_ step60855
  decide +kernel

theorem step60856 : Forces 13 101 10 [1,0,8,0,6,5,0,2,0,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f1483162882),(1,p 0x32c92941320e60e728d1083122082),(1,p 0x65325282239cc14840e1882)] ?_
  decide +kernel

theorem step269071 : Forces 13 101 13 [1,9,8,0,6,5,0,2,0,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step269072 : Forces 13 101 13 [1,9,8,12,6,5,0,2,0,0,4,3] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step269073 : Forces 13 101 13 [1,9,8,0,6,5,12,2,0,0,4,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step269074 : Forces 13 101 13 [1,9,8,0,6,5,0,2,12,0,4,3] [] Required := by
  refine priced 10000 [(741,p 0xc98a48c520992730939468c41852082902),(370,p 0xc98a48c520992730939468a41842082102)] ?_
  decide +kernel

theorem step358496 : Forces 13 101 14 [1,9,8,0,6,5,0,2,0,12,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step358497 : Forces 13 101 14 [1,9,8,13,6,5,0,2,0,12,4,3] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step358498 : Forces 13 101 14 [1,9,8,0,6,5,13,2,0,12,4,3] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step358499 : Forces 13 101 14 [1,9,8,0,6,5,0,2,13,12,4,3] [] Required := by
  refine priced 8 [(1,p 0x992730839468c41842082102)] ?_
  decide +kernel

theorem step269075 : Forces 13 101 13 [1,9,8,0,6,5,0,2,0,12,4,3] [] Required := by
  refine splitGap ?_ step358496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step358497⟩, True.intro⟩, True.intro⟩, step358498⟩, True.intro⟩, step358499⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181230 : Forces 13 101 12 [1,9,8,0,6,5,0,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step269071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step269072⟩, True.intro⟩, True.intro⟩, step269073⟩, True.intro⟩, step269074⟩, step269075⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step113482 : Forces 13 101 11 [1,9,8,0,6,5,0,2,0,0,4,3] [] Required := by
  refine advance 4 6 ?_ step181230
  decide +kernel

theorem step60857 : Forces 13 101 10 [1,9,8,0,6,5,0,2,0,0,4,3] [] Required := by
  refine advance 0 2 ?_ step113482
  decide +kernel

theorem step60858 : Forces 13 101 10 [1,0,8,9,6,5,0,2,0,0,4,3] [] Required := by
  refine priced 18 [(1,p 0xcb262504c939841ca1ce4162882),(1,p 0x65925282641cc1ce5122082),(1,p 0x3299294111ce60e1882)] ?_
  decide +kernel

theorem step60859 : Forces 13 101 10 [1,0,8,0,6,5,9,2,0,0,4,3] [] Required := by
  refine collision 4 6 6 8 11 ?_
  decide +kernel

theorem step60860 : Forces 13 101 10 [1,0,8,0,6,5,0,2,9,0,4,3] [] Required := by
  refine collision 4 6 7 9 11 ?_
  decide +kernel

theorem step113483 : Forces 13 101 11 [1,0,8,0,6,5,0,2,0,9,4,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step113484 : Forces 13 101 11 [1,10,8,0,6,5,0,2,0,9,4,3] [] Required := by
  refine collision 0 2 4 6 11 ?_
  decide +kernel

theorem step113485 : Forces 13 101 11 [1,0,8,10,6,5,0,2,0,9,4,3] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step113486 : Forces 13 101 11 [1,0,8,0,6,5,10,2,0,9,4,3] [] Required := by
  refine priced 10003 [(667,p 0x32625031271293111883162882),(666,p 0x992940b10830e1882)] ?_
  decide +kernel

theorem step113487 : Forces 13 101 11 [1,0,8,0,6,5,0,2,10,9,4,3] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f1483162882),(1,p 0x1320e60e728d1083122082),(1,p 0x2239cc14840e1882)] ?_
  decide +kernel

theorem step60861 : Forces 13 101 10 [1,0,8,0,6,5,0,2,0,9,4,3] [] Required := by
  refine splitGap ?_ step113483 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step113484⟩, True.intro⟩, step113485⟩, True.intro⟩, True.intro⟩, step113486⟩, True.intro⟩, step113487⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28410 : Forces 13 101 9 [1,0,8,0,6,5,0,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step60856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step60857⟩, True.intro⟩, step60858⟩, True.intro⟩, True.intro⟩, step60859⟩, True.intro⟩, step60860⟩, step60861⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28411 : Forces 13 101 9 [1,0,0,8,6,5,0,2,0,0,4,3] [] Required := by
  refine priced 10000 [(118,p 0x32c98941524e610728839069a3082),(706,p 0x32c98941524e61072883906962882),(117,p 0x32c98941120e61072883906962882),(353,p 0xb52838a1082)] ?_
  decide +kernel

theorem step28412 : Forces 13 101 9 [1,0,0,0,6,5,8,2,0,0,4,3] [] Required := by
  refine priced 9999 [(86,p 0x32c98940c49c624c3125268a24082),(29,p 0x32c98940c49c624c2525268a24082),(86,p 0x32c98940c49c624c25251e79e3882),(891,p 0xcb24a5025271a4922082),(431,p 0x65325281638e1882)] ?_
  decide +kernel

theorem step28413 : Forces 13 101 9 [1,0,0,0,6,5,0,2,8,0,4,3] [] Required := by
  refine priced 9 [(1,p 0x32629231482649cc24e51a6922082),(1,p 0x38a1082)] ?_
  decide +kernel

theorem step60862 : Forces 13 101 10 [1,0,0,0,6,5,0,2,0,8,4,3] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc20e51e5962882),(1,p 0x1925282641cc1ce51a4922082),(1,p 0x99294111ce61638e1882)] ?_
  decide +kernel

theorem step358500 : Forces 13 101 14 [1,9,0,0,6,5,0,2,0,8,4,3] [13] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step408674 : Forces 13 101 15 [1,9,13,0,6,5,0,2,0,8,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step445162 : Forces 13 101 17 [1,9,13,14,6,5,0,2,0,8,4,3] [16] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step445163 : Forces 13 101 17 [1,9,13,14,6,5,16,2,0,8,4,3] [] Required := by
  refine collision 0 3 5 8 23 ?_
  decide +kernel

theorem step445164 : Forces 13 101 17 [1,9,13,14,6,5,0,2,16,8,4,3] [] Required := by
  refine collision 2 5 7 12 33 ?_
  decide +kernel

theorem step434105 : Forces 13 101 16 [1,9,13,14,6,5,0,2,0,8,4,3] [] Required := by
  refine splitGap ?_ step445162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445163⟩, True.intro⟩, step445164⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408675 : Forces 13 101 15 [1,9,13,14,6,5,0,2,0,8,4,3] [] Required := by
  refine advance 9 12 ?_ step434105
  decide +kernel

theorem step408676 : Forces 13 101 15 [1,9,13,0,6,5,14,2,0,8,4,3] [] Required := by
  refine priced 4 [(1,p 0x1529281a2106)] ?_
  decide +kernel

theorem step408677 : Forces 13 101 15 [1,9,13,0,6,5,0,2,14,8,4,3] [] Required := by
  refine collision 1 3 8 10 22 ?_
  decide +kernel

theorem step358501 : Forces 13 101 14 [1,9,13,0,6,5,0,2,0,8,4,3] [] Required := by
  refine splitGap ?_ step408674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step408675⟩, True.intro⟩, True.intro⟩, step408676⟩, True.intro⟩, step408677⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408678 : Forces 13 101 15 [1,9,0,13,6,5,0,2,0,8,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step408679 : Forces 13 101 15 [1,9,14,13,6,5,0,2,0,8,4,3] [] Required := by
  refine collision 0 3 3 6 24 ?_
  decide +kernel

theorem step408680 : Forces 13 101 15 [1,9,0,13,6,5,14,2,0,8,4,3] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step408681 : Forces 13 101 15 [1,9,0,13,6,5,0,2,14,8,4,3] [] Required := by
  refine collision 3 6 7 10 24 ?_
  decide +kernel

theorem step358502 : Forces 13 101 14 [1,9,0,13,6,5,0,2,0,8,4,3] [] Required := by
  refine splitGap ?_ step408678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408679⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408680⟩, True.intro⟩, step408681⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step358503 : Forces 13 101 14 [1,9,0,0,6,5,13,2,0,8,4,3] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step358504 : Forces 13 101 14 [1,9,0,0,6,5,0,2,13,8,4,3] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step269076 : Forces 13 101 13 [1,9,0,0,6,5,0,2,0,8,4,3] [] Required := by
  refine splitGap ?_ step358500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step358501⟩, step358502⟩, True.intro⟩, True.intro⟩, step358503⟩, True.intro⟩, step358504⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181231 : Forces 13 101 12 [1,9,0,0,6,5,0,2,0,8,4,3] [] Required := by
  refine advance 9 11 ?_ step269076
  decide +kernel

theorem step113488 : Forces 13 101 11 [1,9,0,0,6,5,0,2,0,8,4,3] [] Required := by
  refine advance 4 6 ?_ step181231
  decide +kernel

theorem step60863 : Forces 13 101 10 [1,9,0,0,6,5,0,2,0,8,4,3] [] Required := by
  refine advance 0 2 ?_ step113488
  decide +kernel

theorem step113489 : Forces 13 101 11 [1,0,9,0,6,5,0,2,0,8,4,3] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step113490 : Forces 13 101 11 [1,10,9,0,6,5,0,2,0,8,4,3] [] Required := by
  refine collision 0 2 4 6 11 ?_
  decide +kernel

theorem step113491 : Forces 13 101 11 [1,0,9,10,6,5,0,2,0,8,4,3] [] Required := by
  refine priced 18 [(1,p 0x3262504c939841ca1ce4162882),(1,p 0x1925282641cc1ce5122082),(1,p 0x99294111ce60e1882)] ?_
  decide +kernel

theorem step113492 : Forces 13 101 11 [1,0,9,0,6,5,10,2,0,8,4,3] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step113493 : Forces 13 101 11 [1,0,9,0,6,5,0,2,10,8,4,3] [] Required := by
  refine collision 7 9 9 11 12 ?_
  decide +kernel

theorem step60864 : Forces 13 101 10 [1,0,9,0,6,5,0,2,0,8,4,3] [] Required := by
  refine splitGap ?_ step113489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step113490⟩, True.intro⟩, step113491⟩, True.intro⟩, True.intro⟩, step113492⟩, True.intro⟩, step113493⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60865 : Forces 13 101 10 [1,0,0,9,6,5,0,2,0,8,4,3] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step60866 : Forces 13 101 10 [1,0,0,0,6,5,9,2,0,8,4,3] [] Required := by
  refine collision 4 6 6 8 11 ?_
  decide +kernel

theorem step60867 : Forces 13 101 10 [1,0,0,0,6,5,0,2,9,8,4,3] [] Required := by
  refine collision 4 6 7 9 11 ?_
  decide +kernel

theorem step28414 : Forces 13 101 9 [1,0,0,0,6,5,0,2,0,8,4,3] [] Required := by
  refine splitGap ?_ step60862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step60863⟩, step60864⟩, step60865⟩, True.intro⟩, True.intro⟩, step60866⟩, True.intro⟩, step60867⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13005 : Forces 13 101 8 [1,0,0,0,6,5,0,2,0,0,4,3] [] Required := by
  refine splitGap ?_ step28408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step28409⟩, step28410⟩, step28411⟩, True.intro⟩, True.intro⟩, step28412⟩, True.intro⟩, step28413⟩, step28414⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6004 : Forces 13 101 7 [1,0,0,0,6,5,0,2,0,0,4,3] [] Required := by
  refine advance 10 12 ?_ step13005
  decide +kernel

theorem step6005 : Forces 13 101 7 [1,0,0,0,0,5,6,2,0,0,4,3] [] Required := by
  refine priced 9999 [(476,p 0x659312818938c4989a689a3082),(476,p 0x194c94a069648e1882),(477,p 0x1925291238e1882)] ?_
  decide +kernel

theorem step6006 : Forces 13 101 7 [1,0,0,0,0,5,0,2,6,0,4,3] [] Required := by
  refine priced 10003 [(526,p 0x64c524629054939899a6962882),(527,p 0x64c52462904c939899a5922082),(1052,p 0x1238a1082)] ?_
  decide +kernel

theorem step28415 : Forces 13 101 9 [1,0,0,0,0,5,0,2,0,6,4,3] [8] Required := by
  refine priced 18 [(1,p 0x3262504c939889e5962882),(1,p 0x324a504c839879a4922082),(1,p 0x264a5044739869638e1882)] ?_
  decide +kernel

theorem step181232 : Forces 13 101 12 [1,8,0,0,0,5,0,2,0,6,4,3] [11] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step269077 : Forces 13 101 13 [1,8,11,0,0,5,0,2,0,6,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62278a41852082902),(1,p 0xc92941320e61e68841842082102),(1,p 0x99294111ce61a2908)] ?_
  decide +kernel

theorem step408682 : Forces 13 101 15 [1,8,11,12,0,5,0,2,0,6,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step408683 : Forces 13 101 15 [1,8,11,12,14,5,0,2,0,6,4,3] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step408684 : Forces 13 101 15 [1,8,11,12,0,5,14,2,0,6,4,3] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step408685 : Forces 13 101 15 [1,8,11,12,0,5,0,2,14,6,4,3] [] Required := by
  refine collision 0 3 8 10 20 ?_
  decide +kernel

theorem step358505 : Forces 13 101 14 [1,8,11,12,0,5,0,2,0,6,4,3] [] Required := by
  refine splitGap ?_ step408682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408683⟩, True.intro⟩, step408684⟩, True.intro⟩, step408685⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269078 : Forces 13 101 13 [1,8,11,12,0,5,0,2,0,6,4,3] [] Required := by
  refine advance 9 12 ?_ step358505
  decide +kernel

theorem step269079 : Forces 13 101 13 [1,8,11,0,12,5,0,2,0,6,4,3] [] Required := by
  refine priced 11 [(1,p 0x64c4a0990730839468a41842082102),(1,p 0x264a504483982108),(3,p 0x2108)] ?_
  decide +kernel

theorem step269080 : Forces 13 101 13 [1,8,11,0,0,5,12,2,0,6,4,3] [] Required := by
  refine collision 1 3 5 8 19 ?_
  decide +kernel

theorem step269081 : Forces 13 101 13 [1,8,11,0,0,5,0,2,12,6,4,3] [] Required := by
  refine collision 0 3 7 10 20 ?_
  decide +kernel

theorem step181233 : Forces 13 101 12 [1,8,11,0,0,5,0,2,0,6,4,3] [] Required := by
  refine splitGap ?_ step269077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step269078⟩, step269079⟩, True.intro⟩, step269080⟩, True.intro⟩, step269081⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269082 : Forces 13 101 13 [1,8,0,11,0,5,0,2,0,6,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step408686 : Forces 13 101 15 [1,8,12,11,0,5,0,2,0,6,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step434106 : Forces 13 101 16 [1,8,12,11,14,5,0,2,0,6,4,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step434107 : Forces 13 101 16 [1,8,12,11,14,5,15,2,0,6,4,3] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step434108 : Forces 13 101 16 [1,8,12,11,14,5,0,2,15,6,4,3] [] Required := by
  refine collision 3 5 8 11 25 ?_
  decide +kernel

theorem step408687 : Forces 13 101 15 [1,8,12,11,14,5,0,2,0,6,4,3] [] Required := by
  refine splitGap ?_ step434106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434107⟩, True.intro⟩, step434108⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408688 : Forces 13 101 15 [1,8,12,11,0,5,14,2,0,6,4,3] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step408689 : Forces 13 101 15 [1,8,12,11,0,5,0,2,14,6,4,3] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step358506 : Forces 13 101 14 [1,8,12,11,0,5,0,2,0,6,4,3] [] Required := by
  refine splitGap ?_ step408686 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408687⟩, True.intro⟩, step408688⟩, True.intro⟩, step408689⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269083 : Forces 13 101 13 [1,8,12,11,0,5,0,2,0,6,4,3] [] Required := by
  refine advance 9 12 ?_ step358506
  decide +kernel

theorem step408690 : Forces 13 101 15 [1,8,0,11,12,5,0,2,0,6,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step408691 : Forces 13 101 15 [1,8,14,11,12,5,0,2,0,6,4,3] [] Required := by
  refine collision 0 3 3 5 23 ?_
  decide +kernel

theorem step434109 : Forces 13 101 16 [1,8,0,11,12,5,14,2,0,6,4,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step434110 : Forces 13 101 16 [1,8,15,11,12,5,14,2,0,6,4,3] [] Required := by
  refine collision 1 3 3 5 23 ?_
  decide +kernel

theorem step434111 : Forces 13 101 16 [1,8,0,11,12,5,14,2,15,6,4,3] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step408692 : Forces 13 101 15 [1,8,0,11,12,5,14,2,0,6,4,3] [] Required := by
  refine splitGap ?_ step434109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step434110⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434111⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408693 : Forces 13 101 15 [1,8,0,11,12,5,0,2,14,6,4,3] [] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step358507 : Forces 13 101 14 [1,8,0,11,12,5,0,2,0,6,4,3] [] Required := by
  refine splitGap ?_ step408690 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408691⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408692⟩, True.intro⟩, step408693⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269084 : Forces 13 101 13 [1,8,0,11,12,5,0,2,0,6,4,3] [] Required := by
  refine advance 9 12 ?_ step358507
  decide +kernel

theorem step269085 : Forces 13 101 13 [1,8,0,11,0,5,12,2,0,6,4,3] [] Required := by
  refine priced 9 [(1,p 0x326250252722314824418820c2),(3,p 0x529418c6)] ?_
  decide +kernel

theorem step269086 : Forces 13 101 13 [1,8,0,11,0,5,0,2,12,6,4,3] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step181234 : Forces 13 101 12 [1,8,0,11,0,5,0,2,0,6,4,3] [] Required := by
  refine splitGap ?_ step269082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269083⟩, True.intro⟩, step269084⟩, True.intro⟩, step269085⟩, True.intro⟩, step269086⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269087 : Forces 13 101 13 [1,8,0,0,11,5,0,2,0,6,4,3] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step408694 : Forces 13 101 15 [1,8,12,0,11,5,0,2,0,6,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step434112 : Forces 13 101 16 [1,8,12,14,11,5,0,2,0,6,4,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step434113 : Forces 13 101 16 [1,8,12,14,11,5,15,2,0,6,4,3] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step434114 : Forces 13 101 16 [1,8,12,14,11,5,0,2,15,6,4,3] [] Required := by
  refine collision 3 5 8 11 25 ?_
  decide +kernel

theorem step408695 : Forces 13 101 15 [1,8,12,14,11,5,0,2,0,6,4,3] [] Required := by
  refine splitGap ?_ step434112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step434113⟩, True.intro⟩, step434114⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step408696 : Forces 13 101 15 [1,8,12,0,11,5,14,2,0,6,4,3] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step408697 : Forces 13 101 15 [1,8,12,0,11,5,0,2,14,6,4,3] [] Required := by
  refine collision 1 3 8 10 20 ?_
  decide +kernel

theorem step358508 : Forces 13 101 14 [1,8,12,0,11,5,0,2,0,6,4,3] [] Required := by
  refine splitGap ?_ step408694 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step408695⟩, True.intro⟩, True.intro⟩, step408696⟩, True.intro⟩, step408697⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269088 : Forces 13 101 13 [1,8,12,0,11,5,0,2,0,6,4,3] [] Required := by
  refine advance 9 12 ?_ step358508
  decide +kernel

theorem step408698 : Forces 13 101 15 [1,8,0,12,11,5,0,2,0,6,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step408699 : Forces 13 101 15 [1,8,14,12,11,5,0,2,0,6,4,3] [] Required := by
  refine collision 0 3 3 5 23 ?_
  decide +kernel

theorem step408700 : Forces 13 101 15 [1,8,0,12,11,5,14,2,0,6,4,3] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step408701 : Forces 13 101 15 [1,8,0,12,11,5,0,2,14,6,4,3] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step358509 : Forces 13 101 14 [1,8,0,12,11,5,0,2,0,6,4,3] [] Required := by
  refine splitGap ?_ step408698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408699⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408700⟩, True.intro⟩, step408701⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step269089 : Forces 13 101 13 [1,8,0,12,11,5,0,2,0,6,4,3] [] Required := by
  refine advance 9 12 ?_ step358509
  decide +kernel

theorem step269090 : Forces 13 101 13 [1,8,0,0,11,5,12,2,0,6,4,3] [] Required := by
  refine priced 9 [(1,p 0x19312812938d24418820c2),(3,p 0x1218c6)] ?_
  decide +kernel

theorem step269091 : Forces 13 101 13 [1,8,0,0,11,5,0,2,12,6,4,3] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step181235 : Forces 13 101 12 [1,8,0,0,11,5,0,2,0,6,4,3] [] Required := by
  refine splitGap ?_ step269087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step269088⟩, step269089⟩, True.intro⟩, True.intro⟩, step269090⟩, True.intro⟩, step269091⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step181236 : Forces 13 101 12 [1,8,0,0,0,5,11,2,0,6,4,3] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step181237 : Forces 13 101 12 [1,8,0,0,0,5,0,2,11,6,4,3] [] Required := by
  refine collision 7 9 9 12 13 ?_
  decide +kernel

theorem step113494 : Forces 13 101 11 [1,8,0,0,0,5,0,2,0,6,4,3] [] Required := by
  refine splitGap ?_ step181232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step181233⟩, step181234⟩, step181235⟩, True.intro⟩, step181236⟩, True.intro⟩, step181237⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60868 : Forces 13 101 10 [1,8,0,0,0,5,0,2,0,6,4,3] [] Required := by
  refine advance 9 11 ?_ step113494
  decide +kernel

theorem step28416 : Forces 13 101 9 [1,8,0,0,0,5,0,2,0,6,4,3] [] Required := by
  refine advance 0 2 ?_ step60868
  decide +kernel

theorem step28417 : Forces 13 101 9 [1,0,8,0,0,5,0,2,0,6,4,3] [] Required := by
  refine priced 10000 [(857,p 0x1931282641cc44d1883122082),(286,p 0x1525282241cc34b10830e1882),(428,p 0x1325282241cc34b10830e1882),(286,p 0x1325282241cc34910830e1882),(429,p 0xb10840a1082)] ?_
  decide +kernel

theorem step60869 : Forces 13 101 10 [1,0,0,8,0,5,0,2,0,6,4,3] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc4472905962882),(1,p 0x1925282641cc3c62904922082),(1,p 0x1325282239cc34529038e1882)] ?_
  decide +kernel

theorem step60870 : Forces 13 101 10 [1,9,0,8,0,5,0,2,0,6,4,3] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step60871 : Forces 13 101 10 [1,0,9,8,0,5,0,2,0,6,4,3] [] Required := by
  refine priced 10000 [(769,p 0xc98941320e622314818a3122082),(385,p 0x54a4a0890730d18a4122082),(769,p 0x4c94a0890730d14a40e1882)] ?_
  decide +kernel

theorem step60872 : Forces 13 101 10 [1,0,0,8,9,5,0,2,0,6,4,3] [] Required := by
  refine priced 61 [(1,p 0xc98941524e610728839069a3082),(3,p 0xc98941524e61072883906962882),(1,p 0xc98941324e61072883906962882),(1,p 0xc96941120e61072873905962882)] ?_
  decide +kernel

theorem step60873 : Forces 13 101 10 [1,0,0,8,0,5,9,2,0,6,4,3] [] Required := by
  refine priced 20 [(1,p 0xc98940c49c624c4c829089a3082),(3,p 0x12948529448a1082)] ?_
  decide +kernel

theorem step60874 : Forces 13 101 10 [1,0,0,8,0,5,0,2,9,6,4,3] [] Required := by
  refine priced 18 [(1,p 0x2649cc4472905962882),(1,p 0x2641cc3c62904922082),(1,p 0x2239cc34529038e1882)] ?_
  decide +kernel

theorem step28418 : Forces 13 101 9 [1,0,0,8,0,5,0,2,0,6,4,3] [] Required := by
  refine splitGap ?_ step60869 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step60870⟩, step60871⟩, True.intro⟩, step60872⟩, True.intro⟩, step60873⟩, True.intro⟩, step60874⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28419 : Forces 13 101 9 [1,0,0,0,8,5,0,2,0,6,4,3] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step28420 : Forces 13 101 9 [1,0,0,0,0,5,8,2,0,6,4,3] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step28421 : Forces 13 101 9 [1,0,0,0,0,5,0,2,8,6,4,3] [] Required := by
  refine collision 7 9 9 11 10 ?_
  decide +kernel

theorem step13006 : Forces 13 101 8 [1,0,0,0,0,5,0,2,0,6,4,3] [] Required := by
  refine splitGap ?_ step28415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step28416⟩, step28417⟩, step28418⟩, step28419⟩, True.intro⟩, step28420⟩, True.intro⟩, step28421⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step6007 : Forces 13 101 7 [1,0,0,0,0,5,0,2,0,6,4,3] [] Required := by
  refine advance 10 12 ?_ step13006
  decide +kernel

theorem step2288 : Forces 13 101 6 [1,0,0,0,0,0,5,2,0,0,4,3] [] Required := by
  refine collision 6 8 10 12 7 ?_
  decide +kernel

theorem step2289 : Forces 13 101 6 [1,0,0,0,0,0,0,2,5,0,4,3] [] Required := by
  refine collision 7 9 10 12 7 ?_
  decide +kernel

theorem step2290 : Forces 13 101 6 [1,0,0,0,0,0,0,2,0,5,4,3] [] Required := by
  refine priced 10000 [(119,p 0x64c4a0aa28a26962882),(952,p 0x64c4a09a289a5922082),(239,p 0x94a48a269648e1882),(1190,p 0x79a59238a1082)] ?_
  decide +kernel

theorem step147 : Forces 13 101 4 [1,0,0,0,0,0,0,0,2,0,0,0] [3] Required := by
  refine priced 18 [(1,p 0x196593149329a689e5962882),(1,p 0x196593149269a279a4922082),(1,p 0x659314a2689e69638e1882),(6,p 0x6318)] ?_
  decide +kernel

theorem step2291 : Forces 13 101 6 [1,3,0,0,0,0,0,0,2,0,0,0] [5] Required := by
  refine priced 18 [(1,p 0xcb2c98a4994d344f2c518828c2),(1,p 0xcb2c98a4934d13cd24418820c2),(1,p 0x32c98a51344f34b1c318818c2),(6,p 0x6318)] ?_
  decide +kernel

theorem step2292 : Forces 13 101 6 [1,3,5,0,0,0,0,0,2,0,0,0] [] Required := by
  refine priced 10002 [(204,p 0x65964c524ca69a668c41852082102),(204,p 0x65964c524ba69a668c41852082102),(204,p 0x65964c524ba699e68a41852082102),(102,p 0x65964c5249a699e58a41852082102),(102,p 0x65964c5249a689e58a41852082102),(102,p 0x65964c5249a689e58a41842082102),(306,p 0x65964c5249a679e58a41842082102),(205,p 0x32cb262924d33cf2c420c2104),(204,p 0x19316b2679e314a),(204,p 0x64b5ac318c),(3469,p 0x6318)] ?_
  decide +kernel

theorem step2293 : Forces 13 101 6 [1,3,0,5,0,0,0,0,2,0,0,0] [] Required := by
  refine priced 10000 [(667,p 0x65964c524ca69a239482c518828c2),(666,p 0x65964c5249a689e314824418820c2),(4000,p 0x6318)] ?_
  decide +kernel

theorem step2294 : Forces 13 101 6 [1,3,0,0,5,0,0,0,2,0,0,0] [] Required := by
  refine priced 10001 [(417,p 0x65964c524cae992628f34618830c2),(208,p 0x65964c524baa990628d2c518828c2),(208,p 0x65964c524aa688e628d2c518828c2),(417,p 0x65964b5249a278e628b1c318818c2),(208,p 0x64b5ac39ce)] ?_
  decide +kernel

theorem step2295 : Forces 13 101 6 [1,3,0,0,0,5,0,0,2,0,0,0] [] Required := by
  refine priced 10002 [(26,p 0x65964c524cb259cc5513c718838c2),(394,p 0x65964c524caa51cc4cf34618830c2),(394,p 0x65964c524aa641cc3cd24418820c2),(315,p 0x65964c5249a641cc3cd24418820c2),(26,p 0x6595ca5249a241cc3c91c318818c2),(157,p 0x6595ca52499e39cc3491c318818c2),(27,p 0xcb2b94a4933c7398314a1c318818c2)] ?_
  decide +kernel

theorem step2296 : Forces 13 101 6 [1,3,0,0,0,0,5,0,2,0,0,0] [] Required := by
  refine priced 10002 [(476,p 0x65964c524b9483934cf2c518828c2),(476,p 0x65964c52499283913cd24418820c2),(477,p 0x65964c52499283913cb24418820c2),(476,p 0x64b5ac294a),(476,p 0x325ad6)] ?_
  decide +kernel

theorem step2297 : Forces 13 101 6 [1,3,0,0,0,0,0,5,2,0,0,0] [] Required := by
  refine priced 10003 [(400,p 0x65964c52462905534cf34518828c2),(89,p 0x65964c52462904d344f2c518828c2),(400,p 0x65964c52462904d344d2c518828c2),(44,p 0x65964c5245a904d33cb24418820c2),(89,p 0x65964b52452904d33c924418820c2),(45,p 0x65964b52452904d134924418820c2),(89,p 0x6595cb52452904d134924418820c2)] ?_
  decide +kernel

end Pure13L101
